#!/usr/bin/env python3
"""
Allen Cell Types Raw NWB Long-Square Sweep Extractor (Discovery / Audit Split).
Downloads each specimen NWB file temporarily, computes SHA-256, extracts raw voltage/stimulus
and spike-time metrics for all Long Square sweeps, and deletes the temporary NWB file.
Handles Allen NWB v1 unit/conversion metadata quirks safely (Amps vs pA, Volts vs mV).
"""
import argparse
import concurrent.futures
import csv
import hashlib
import json
import os
import time

import numpy as np

HEADERS = {
    "User-Agent": "Mozilla/5.0 (compatible; Google-Agent; +https://developers.google.com/crawling/docs/crawlers-fetchers/google-agent)"
}


def decode_scalar(val):
    if isinstance(val, (bytes, np.bytes_)):
        return val.decode("utf-8", errors="ignore")
    if isinstance(val, np.ndarray) and val.size == 1:
        return decode_scalar(val.item())
    return val


def to_mv(v_raw):
    v = v_raw.astype(np.float64)
    med_abs = float(np.median(np.abs(v)))
    if med_abs < 1.5:
        return v * 1000.0
    return v


def to_pa(stim_raw):
    s = stim_raw.astype(np.float64)
    mx = float(np.max(np.abs(s)))
    if mx == 0.0:
        return s
    if mx < 1e-6:
        return s * 1e12
    return s


def find_step_window(stim_pa, rate, amp_pa):
    if abs(amp_pa) < 1e-6:
        return None, None, None
    tol = max(5.0, 0.10 * abs(amp_pa))
    mask = np.abs(stim_pa - amp_pa) <= tol
    if not np.any(mask):
        return None, None, None
    padded = np.concatenate(([False], mask, [False]))
    diff = np.diff(padded.astype(np.int8))
    starts = np.where(diff == 1)[0]
    ends = np.where(diff == -1)[0]
    lengths = ends - starts
    best = int(np.argmax(lengths))
    dur = lengths[best] / rate
    if dur < 0.5:
        return None, None, None
    return starts[best] / rate, ends[best] / rate, dur


def extract_one_specimen(item):
    import h5py
    import requests
    sid = item["specimen__id"]
    wkf_id = item["erwkf__id"]
    url = f"https://api.brain-map.org/api/v2/well_known_file_download/{wkf_id}"
    tmp_path = f"/tmp/nwb_{sid}_{wkf_id}.nwb"
    t0 = time.time()
    try:
        last_err = None
        for attempt in range(3):
            try:
                with requests.get(url, headers=HEADERS, stream=True, timeout=(20, 120)) as r:
                    r.raise_for_status()
                    h = hashlib.sha256()
                    total_bytes = 0
                    with open(tmp_path, "wb") as out:
                        for chunk in r.iter_content(chunk_size=1024 * 512):
                            if chunk:
                                out.write(chunk)
                                h.update(chunk)
                                total_bytes += len(chunk)
                sha256_hex = h.hexdigest()
                last_err = None
                break
            except Exception as e:
                last_err = str(e)
                time.sleep(2 * (attempt + 1))
        if last_err is not None:
            return {"meta": item, "status": f"DOWNLOAD_ERROR: {last_err}", "sha256": "", "file_size_bytes": 0, "elapsed_s": round(time.time() - t0, 2), "sweeps": []}

        sweeps_out = []
        with h5py.File(tmp_path, "r") as f:
            ts_grp = f["acquisition"]["timeseries"]
            sp_grp = f["stimulus"]["presentation"]
            st_grp = f["analysis"]["spike_times"] if "analysis" in f and "spike_times" in f["analysis"] else None

            for k in sorted(ts_grp.keys()):
                s = ts_grp[k]
                if "aibs_stimulus_name" not in s:
                    continue
                sname = str(decode_scalar(s["aibs_stimulus_name"][()])).strip()
                if sname != "Long Square":
                    continue
                if "aibs_stimulus_amplitude_pa" not in s:
                    continue
                amp_pa = float(decode_scalar(s["aibs_stimulus_amplitude_pa"][()]))
                if not np.isfinite(amp_pa) or amp_pa <= 0:
                    continue

                rate = float(s["starting_time"].attrs["rate"])
                v_mv = to_mv(s["data"][()])
                stim_pa = to_pa(sp_grp[k]["data"][()])

                t_start, t_end, dur = find_step_window(stim_pa, rate, amp_pa)
                if t_start is None:
                    continue

                b0 = max(0, int((t_start - 0.25) * rate))
                b1 = max(b0 + 10, int((t_start - 0.05) * rate))
                pre_vm = float(np.median(v_mv[b0:b1]))
                pre_noise = float(np.std(v_mv[b0:b1]))

                bb = None
                if "bridge_balance" in s:
                    try:
                        bb_val = float(decode_scalar(s["bridge_balance"][()]))
                        if np.isfinite(bb_val):
                            bb = bb_val
                    except Exception:
                        bb = None

                p0 = int((t_start + 0.75 * dur) * rate)
                p1 = max(p0 + 10, int((t_end - 0.02) * rate))
                tail_vm = float(np.median(v_mv[p0:min(p1, len(v_mv))]))

                st_all = st_grp[k][()].astype(np.float64) if (st_grp is not None and k in st_grp) else np.array([], dtype=np.float64)
                st_in = st_all[(st_all >= t_start) & (st_all <= t_end)]
                st_rel = np.sort(st_in - t_start)
                n_sp = int(len(st_rel))

                peaks, troughs = [], []
                for idx_sp, t_abs in enumerate(np.sort(st_in)):
                    i0 = max(0, int((t_abs - 0.001) * rate))
                    i1 = min(len(v_mv), int((t_abs + 0.003) * rate))
                    if i1 > i0:
                        pk_idx = i0 + int(np.argmax(v_mv[i0:i1]))
                        peaks.append(float(v_mv[pk_idx]))
                        t0_tr = min(len(v_mv) - 1, pk_idx + int(0.001 * rate))
                        t_next = st_in[idx_sp + 1] if idx_sp + 1 < n_sp else t_end
                        t1_tr = min(len(v_mv), int(min(t_abs + 0.015, t_next) * rate))
                        if t1_tr > t0_tr:
                            troughs.append(float(np.min(v_mv[t0_tr:t1_tr])))

                isis_all = np.diff(st_rel) * 1000.0 if n_sp >= 2 else np.array([])
                st_ss = st_rel[st_rel >= 0.20]
                isis_ss = np.diff(st_ss) * 1000.0 if len(st_ss) >= 2 else np.array([])
                st_early = st_rel[st_rel <= 0.25]
                isis_early = np.diff(st_early) * 1000.0 if len(st_early) >= 2 else np.array([])
                st_late = st_rel[st_rel >= 0.50]
                isis_late = np.diff(st_late) * 1000.0 if len(st_late) >= 2 else np.array([])

                sweeps_out.append({
                    "sweep_key": k,
                    "amp_pa": round(amp_pa, 2),
                    "t_start_s": round(t_start, 4),
                    "step_dur_s": round(dur, 4),
                    "rate_hz": rate,
                    "pre_vm_mv": round(pre_vm, 3),
                    "pre_noise_rms_mv": round(pre_noise, 3),
                    "bridge_balance_mohm": round(bb, 3) if bb is not None else None,
                    "tail_vm_mv": round(tail_vm, 3),
                    "n_spikes": n_sp,
                    "t_first_rel_s": round(float(st_rel[0]), 4) if n_sp >= 1 else None,
                    "t_last_rel_s": round(float(st_rel[-1]), 4) if n_sp >= 1 else None,
                    "isi_first_ms": round(float(isis_all[0]), 3) if len(isis_all) >= 1 else None,
                    "isi_med_all_ms": round(float(np.median(isis_all)), 3) if len(isis_all) >= 1 else None,
                    "isi_ss_ms": round(float(np.median(isis_ss)), 3) if len(isis_ss) >= 2 else None,
                    "n_isis_ss": int(len(isis_ss)),
                    "isi_early_ms": round(float(np.median(isis_early)), 3) if len(isis_early) >= 1 else None,
                    "isi_late_ms": round(float(np.median(isis_late)), 3) if len(isis_late) >= 1 else None,
                    "ap_peak_mean_mv": round(float(np.mean(peaks)), 3) if peaks else None,
                    "ap_peak_first3_mv": round(float(np.mean(peaks[:3])), 3) if len(peaks) >= 3 else (round(float(np.mean(peaks)), 3) if peaks else None),
                    "ap_peak_last3_mv": round(float(np.mean(peaks[-3:])), 3) if len(peaks) >= 3 else (round(float(np.mean(peaks)), 3) if peaks else None),
                    "ap_peak_drop_within_mv": round(float(np.mean(peaks[:3]) - np.mean(peaks[-3:])), 3) if len(peaks) >= 6 else None,
                    "trough_mean_mv": round(float(np.mean(troughs)), 3) if troughs else None,
                    "trough_last3_mv": round(float(np.mean(troughs[-3:])), 3) if len(troughs) >= 3 else (round(float(np.mean(troughs)), 3) if troughs else None),
                })

        sweeps_out.sort(key=lambda x: (x["amp_pa"], x["sweep_key"]))
        return {"meta": item, "status": "OK", "sha256": sha256_hex, "file_size_bytes": total_bytes, "elapsed_s": round(time.time() - t0, 2), "sweeps": sweeps_out}
    except Exception as e:
        return {"meta": item, "status": f"PARSE_ERROR: {e}", "sha256": "", "file_size_bytes": 0, "elapsed_s": round(time.time() - t0, 2), "sweeps": []}
    finally:
        if os.path.exists(tmp_path):
            try:
                os.remove(tmp_path)
            except OSError:
                pass


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--split", choices=["discovery", "audit"], required=True)
    ap.add_argument("--workers", type=int, default=6)
    ap.add_argument("--split-file", default="cohort_split.json")
    ap.add_argument("--out-dir", default=".")
    ap.add_argument("--only-empty", action="store_true")
    args = ap.parse_args()

    with open(args.split_file) as f:
        items = json.load(f)[args.split]
    out_json = os.path.join(args.out_dir, f"{args.split}_sweeps.json")
    existing = {}
    if args.only_empty and os.path.exists(out_json):
        with open(out_json) as f:
            for r in json.load(f):
                if r["status"] == "OK" and len(r["sweeps"]) > 0:
                    existing[r["meta"]["specimen__id"]] = r

    to_run = [it for it in items if it["specimen__id"] not in existing]
    results = list(existing.values())
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as ex:
        for res in ex.map(extract_one_specimen, to_run):
            results.append(res)

    results.sort(key=lambda r: r["meta"]["specimen__id"])
    with open(out_json, "w") as f:
        json.dump(results, f, indent=2)

    out_csv = os.path.join(args.out_dir, f"allen_{args.split}_manifest.csv")
    with open(out_csv, "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["specimen__id", "donor__id", "erwkf__id", "species", "dendrite_type", "layer", "cre_line", "sha256", "file_size_bytes", "n_long_square_pos_sweeps", "status"])
        for r in results:
            m = r["meta"]
            w.writerow([m["specimen__id"], m["donor__id"], m["erwkf__id"], m["species"], m["dendrite_type"], m.get("layer", ""), m.get("cre_line", ""), r["sha256"], r["file_size_bytes"], len(r["sweeps"]), r["status"]])


if __name__ == "__main__":
    main()
