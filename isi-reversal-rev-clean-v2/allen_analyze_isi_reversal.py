#!/usr/bin/env python3
"""
Pre-frozen Allen NWB Long-Square ISI Reversal & Confounder Analysis.
"""
import argparse
import json
import math
from collections import defaultdict

import numpy as np


def wilson_ci(k, n, z=1.959963984540054):
    if n == 0:
        return (0.0, 0.0)
    p = k / n
    denom = 1.0 + z * z / n
    center = (p + z * z / (2.0 * n)) / denom
    half = (z * math.sqrt((p * (1.0 - p) + z * z / (4.0 * n)) / n)) / denom
    lo = 0.0 if k == 0 else max(0.0, center - half)
    hi = 1.0 if k == n else min(1.0, center + half)
    return (lo, hi)


def donor_bootstrap_prop(rows, key, n_boot=2000, seed=20261222):
    if not rows:
        return (0.0, 0.0, 0.0)
    by_donor = defaultdict(list)
    for r in rows:
        by_donor[r["donor__id"]].append(1.0 if r[key] else 0.0)
    donors = sorted(by_donor.keys())
    obs = float(np.mean([1.0 if r[key] else 0.0 for r in rows]))
    rng = np.random.default_rng(seed)
    n_d = len(donors)
    boots = np.empty(n_boot, dtype=np.float64)
    for b in range(n_boot):
        idx = rng.integers(0, n_d, size=n_d)
        vals = []
        for i in idx:
            vals.extend(by_donor[donors[i]])
        boots[b] = np.mean(vals)
    lo, hi = np.percentile(boots, [2.5, 97.5])
    return (obs, float(lo), float(hi))


def deduplicate_sweeps(sweeps):
    bins = defaultdict(list)
    for sw in sweeps:
        amp_bin = int(round(sw["amp_pa"] / 5.0) * 5)
        bins[amp_bin].append(sw)
    out = []
    for amp_bin in sorted(bins.keys()):
        cands = bins[amp_bin]
        cands.sort(key=lambda s: (
            0 if (-95.0 <= s["pre_vm_mv"] <= -40.0 and 0.95 <= s["step_dur_s"] <= 1.05) else 1,
            s["bridge_balance_mohm"] if s["bridge_balance_mohm"] is not None else 999.0,
            s["sweep_key"],
        ))
        out.append(cands[0])
    out.sort(key=lambda s: s["amp_pa"])
    return out


def eval_reversal(sweeps, metric_key, thresh_ratio=1.10, min_di_pa=20.0):
    valid = [s for s in sweeps if s.get(metric_key) is not None and np.isfinite(s[metric_key])]
    if len(valid) < 2:
        return False, None, None, None
    min_idx = int(np.argmin([s[metric_key] for s in valid]))
    s_min = valid[min_idx]
    v_min = s_min[metric_key]
    best_rev = None
    best_ratio = 1.0
    for s in valid[min_idx + 1:]:
        if s["amp_pa"] - s_min["amp_pa"] >= min_di_pa:
            ratio = s[metric_key] / v_min if v_min > 0 else 1.0
            if ratio >= thresh_ratio and ratio > best_ratio:
                best_ratio = ratio
                best_rev = s
    return (best_rev is not None), s_min, best_rev, (round(best_ratio, 4) if best_rev else 1.0)


def analyze_cell(rec):
    m = rec["meta"]
    base = {
        "specimen__id": m["specimen__id"],
        "donor__id": m["donor__id"],
        "species": m["species"],
        "dendrite_type": m["dendrite_type"],
        "layer": m.get("layer") or "Unknown",
        "cre_line": m.get("cre_line") or "None",
        "status": rec["status"],
        "n_pos_ls_raw": len(rec["sweeps"]),
    }
    if rec["status"] != "OK":
        base["eligible"] = False
        base["excl_reason"] = "download_or_parse_error"
        return base

    dedup = deduplicate_sweeps(rec["sweeps"])
    qc = [s for s in dedup if -95.0 <= s["pre_vm_mv"] <= -40.0 and 0.95 <= s["step_dur_s"] <= 1.05]
    sust = [
        s for s in qc
        if s["n_spikes"] >= 5 and s["t_last_rel_s"] is not None and s["t_last_rel_s"] >= 0.50
        and s["isi_ss_ms"] is not None and s["n_isis_ss"] >= 2
    ]
    base["n_qc_pos"] = len(qc)
    base["n_sust"] = len(sust)
    base["span_sust_pa"] = round(sust[-1]["amp_pa"] - sust[0]["amp_pa"], 2) if len(sust) >= 2 else 0.0

    any_db = False
    max_n_sp = max((s["n_spikes"] for s in qc), default=0)
    if max_n_sp >= 5:
        pk = int(np.argmax([s["n_spikes"] for s in qc]))
        for s in qc[pk + 1:]:
            if s["amp_pa"] - qc[pk]["amp_pa"] >= 20.0 and (s["n_spikes"] < 0.75 * max_n_sp or (s["t_last_rel_s"] is not None and s["t_last_rel_s"] < 0.75)):
                any_db = True
                break
    base["any_db_collapse_all_qc"] = any_db

    if len(sust) < 4 or base["span_sust_pa"] < 60.0:
        base["eligible"] = False
        base["excl_reason"] = "fewer_than_4_qc_pos_sweeps" if len(qc) < 4 else ("early_db_before_4_sustained" if any_db else ("fewer_than_4_sustained_sweeps" if len(sust) < 4 else "narrow_current_span_lt_60pa"))
        return base

    base["eligible"] = True
    rev10, s_min, s_rev, ratio10 = eval_reversal(sust, "isi_ss_ms", 1.10, 20.0)
    adapt = round(s_min["isi_late_ms"] / s_min["isi_first_ms"], 3) if (s_min["isi_late_ms"] and s_min["isi_first_ms"]) else None
    base.update({
        "REV_SS_10": rev10,
        "rev_ratio": ratio10,
        "adapt_late_over_first_at_min": adapt,
        "has_higher_sweep_after_min": any(s["amp_pa"] - s_min["amp_pa"] >= 20.0 for s in sust),
    })

    rev_clean = False
    if rev10 and s_rev is not None:
        bb_raw = s_rev["bridge_balance_mohm"]
        bb_rev = (bb_raw / 1e6 if (bb_raw is not None and bb_raw > 1000.0) else bb_raw)
        vm_drift = abs(s_rev["pre_vm_mv"] - s_min["pre_vm_mv"])
        ap_drop_vs_min = (s_min["ap_peak_mean_mv"] - s_rev["ap_peak_mean_mv"]) if (s_min["ap_peak_mean_mv"] is not None and s_rev["ap_peak_mean_mv"] is not None) else None
        ap_drop_within = s_rev["ap_peak_drop_within_mv"]
        rev_clean = bool(
            (s_rev["t_last_rel_s"] or 0.0) >= 0.85
            and (ap_drop_vs_min is None or ap_drop_vs_min < 10.0)
            and (ap_drop_within is None or ap_drop_within < 15.0)
            and (bb_rev is None or bb_rev <= 25.0)
            and vm_drift <= 5.0
        )
    base["REV_CLEAN"] = rev_clean
    return base


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--split", choices=["discovery", "audit"], required=True)
    args = ap.parse_args()
    with open(f"{args.split}_sweeps.json") as f:
        cells = [analyze_cell(r) for r in json.load(f)]
    with open(f"{args.split}_analysis.json", "w") as f:
        json.dump(cells, f, indent=2)
    elig = [c for c in cells if c["eligible"]]
    print(f"{args.split}: eligible={len(elig)}/{len(cells)}, REV_SS_10={sum(c['REV_SS_10'] for c in elig)}, REV_CLEAN={sum(c['REV_CLEAN'] for c in elig)}")
