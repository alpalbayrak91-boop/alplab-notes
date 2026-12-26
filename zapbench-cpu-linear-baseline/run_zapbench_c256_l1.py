#!/usr/bin/env python3
"""Standalone CPU-only ZAPBench full-brain (71,721 neurons) linear baseline: C256_global_L1_exact.

Single-command reproduction (zero GPU, zero external accounts, pure Python + NumPy + requests):
    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 run_zapbench_c256_l1.py

Method:
- Streams public ZAPBench zarr3 traces (240930_traces, 7,879 x 71,721 float32, 141 neuron strips)
  from Google Cloud Storage (`zapbench-release`) into a temporary memmap file.
- Pass 1: Accumulates exact temporal Gram matrices G = Z @ Z^T over all 71,721 neurons across the
  8 in-distribution training conditions' `train` splits (197,663,076 neuron-windows) and solves
  exact global Ridge regression (C=256, H=32, 8,224 parameters, alpha=1000.0) in closed form.
- Pass 1b: Warm-starts from the closed-form Ridge weights and runs 500 Adam steps of exact L1
  (MAE-aligned, delta=0.0) fine-tuning strictly on `train` splits (cosine schedule 3e-4 -> 3e-5
  over 600 steps stopped at 500, weight_decay=1e-4, t_batch=32, n_batch=256, seed=42).
- Pass 2: Evaluates on all 71,721 neurons across all 8 in-distribution `test` splits plus the
  unseen `taxis` (`test_holdout`) condition and compares against official `combined.json` C=256.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
import json
import math
import os
import time
from typing import Dict, List, Optional, Sequence, Tuple
import urllib.request

import numpy as np

try:
    import requests
except ImportError:
    requests = None

# Exact constants from google-research/zapbench/zapbench/constants.py
CONDITION_OFFSETS: Tuple[int, ...] = (0, 649, 2422, 3078, 3735, 5047, 5638, 6623, 7279, 7879)
CONDITION_PADDING: int = 1
CONDITIONS_TRAIN: Tuple[int, ...] = (0, 1, 2, 4, 5, 6, 7, 8)
CONDITIONS_HOLDOUT: Tuple[int, ...] = (3,)
CONDITION_NAMES: Tuple[str, ...] = (
    "gain",
    "dots",
    "flash",
    "taxis",
    "turning",
    "position",
    "open loop",
    "rotation",
    "dark",
)
VAL_FRACTION: float = 0.1
TEST_FRACTION: float = 0.2
MAX_CONTEXT_LENGTH: int = 256
PREDICTION_WINDOW_LENGTH: int = 32
TOTAL_TIMESTEPS: int = 7879
TOTAL_NEURONS: int = 71721
CHUNK_T: int = 512
CHUNK_N: int = 512
NUM_T_CHUNKS: int = math.ceil(TOTAL_TIMESTEPS / CHUNK_T)  # 16
NUM_N_CHUNKS: int = math.ceil(TOTAL_NEURONS / CHUNK_N)    # 141

ZARR_BASE_URL = "https://storage.googleapis.com/zapbench-release/volumes/20240930/traces/c"
COMBINED_JSON_URL = "https://storage.googleapis.com/zapbench-release/dataframes/20250131/combined.json"
USER_AGENT = (
    "Mozilla/5.0 (compatible; Google-Agent; "
    "+https://developers.google.com/crawling/docs/crawlers-fetchers/google-agent)"
)
MEMMAP_DEFAULT = "/tmp/zapbench_fullbrain_traces.dat"


def get_condition_bounds(condition: int) -> Tuple[int, int]:
    if condition < 0 or condition >= len(CONDITION_OFFSETS) - 1:
        raise ValueError(f"condition must be in [0, {len(CONDITION_OFFSETS) - 2}]")
    return (
        CONDITION_OFFSETS[condition] + CONDITION_PADDING,
        CONDITION_OFFSETS[condition + 1] - CONDITION_PADDING,
    )


def adjust_condition_bounds_for_split(
    split: str,
    inclusive_min: int,
    exclusive_max: int,
    num_timesteps_context: int,
) -> Tuple[int, int]:
    num_timesteps_total = exclusive_max - inclusive_min
    num_timesteps_test = int(num_timesteps_total * TEST_FRACTION)
    num_timesteps_val = int(num_timesteps_total * VAL_FRACTION)
    num_timesteps_train = num_timesteps_total - num_timesteps_test - num_timesteps_val

    if split == "train":
        exclusive_max = inclusive_min + num_timesteps_train
    elif split == "val":
        exclusive_max = inclusive_min + num_timesteps_train + num_timesteps_val
        inclusive_min += num_timesteps_train - num_timesteps_context
    elif split == "test":
        inclusive_min += num_timesteps_train + num_timesteps_val - num_timesteps_context
    elif split == "test_holdout":
        inclusive_min += MAX_CONTEXT_LENGTH - num_timesteps_context
    else:
        raise ValueError(f"Unsupported split: {split}")

    if not (0 <= inclusive_min < exclusive_max):
        raise ValueError(f"Invalid bounds: [{inclusive_min}, {exclusive_max})")
    return inclusive_min, exclusive_max


def get_num_windows(inclusive_min: int, exclusive_max: int, context: int) -> int:
    return exclusive_max - inclusive_min - PREDICTION_WINDOW_LENGTH - context + 1


def _make_session():
    if requests is None:
        return None
    sess = requests.Session()
    adapter = requests.adapters.HTTPAdapter(pool_connections=32, pool_maxsize=32, max_retries=3)
    sess.mount("https://", adapter)
    sess.headers.update({"User-Agent": USER_AGENT})
    return sess


def fetch_chunk_raw(tc: int, nc: int, session=None) -> bytes:
    url = f"{ZARR_BASE_URL}/{tc}/{nc}"
    if session is not None:
        r = session.get(url, timeout=30)
        r.raise_for_status()
        return r.content
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=30) as resp:
        return resp.read()


def load_single_neuron_strip(
    nc: int,
    session=None,
    max_workers: int = 16,
) -> Tuple[np.ndarray, int]:
    """Load one neuron chunk nc (up to 512 neurons x 7,879 timesteps) as float32."""
    valid_n = min(CHUNK_N, TOTAL_NEURONS - nc * CHUNK_N)
    own_session = session is None
    if own_session:
        session = _make_session()
    try:
        def _get(tc: int) -> Tuple[int, np.ndarray, int]:
            raw = fetch_chunk_raw(tc, nc, session=session)
            arr = np.frombuffer(raw, dtype="<f4").reshape(CHUNK_T, CHUNK_N)
            return tc, arr, len(raw)

        parts: List[Optional[np.ndarray]] = [None] * NUM_T_CHUNKS
        nbytes = 0
        with ThreadPoolExecutor(max_workers=max_workers) as pool:
            for tc, arr, nb in pool.map(_get, range(NUM_T_CHUNKS)):
                parts[tc] = arr
                nbytes += nb
        strip = np.concatenate(parts, axis=0)[:TOTAL_TIMESTEPS, :valid_n].copy()
        return strip, nbytes
    finally:
        if own_session and session is not None:
            session.close()


def accumulate_gram_exact(
    traces: np.ndarray,
    conditions: Sequence[int],
    split: str,
    context: int,
) -> Tuple[np.ndarray, np.ndarray, int]:
    """Exact (C+1)x(C+1) X^T X and (C+1)xH X^T Y via temporal Gram matrix G = Z @ Z.T."""
    h = PREDICTION_WINDOW_LENGTH
    d = context + 1
    xtx = np.zeros((d, d), dtype=np.float64)
    xty = np.zeros((d, h), dtype=np.float64)
    n_samples = 0
    n_neurons = traces.shape[1]

    for cond in conditions:
        lo, hi = adjust_condition_bounds_for_split(split, *get_condition_bounds(cond), context)
        n_win = get_num_windows(lo, hi, context)
        if n_win <= 0:
            continue
        z = traces[lo:hi, :].astype(np.float64)
        g = z @ z.T
        s = z.sum(axis=1)

        s_prefix = np.concatenate([[0.0], np.cumsum(s)])
        s_win = s_prefix[n_win : n_win + context + h] - s_prefix[: context + h]

        for d_off in range(context):
            diag = np.diagonal(g, offset=d_off)
            dp = np.concatenate([[0.0], np.cumsum(diag)])
            ks = np.arange(context - d_off)
            vals = dp[ks + n_win] - dp[ks]
            xtx[ks, ks + d_off] += vals
            if d_off > 0:
                xtx[ks + d_off, ks] += vals

        for d_off in range(1, context + h):
            diag = np.diagonal(g, offset=d_off)
            dp = np.concatenate([[0.0], np.cumsum(diag)])
            k_min = max(0, context - d_off)
            k_max = min(context, context + h - d_off)
            if k_min < k_max:
                ks = np.arange(k_min, k_max)
                js = ks + d_off - context
                xty[ks, js] += dp[ks + n_win] - dp[ks]

        xtx[:context, context] += s_win[:context]
        xtx[context, :context] += s_win[:context]
        xtx[context, context] += float(n_win * n_neurons)
        xty[context, :] += s_win[context : context + h]
        n_samples += n_win * n_neurons

    return xtx, xty, n_samples


def solve_ridge(xtx: np.ndarray, xty: np.ndarray, alpha: float) -> np.ndarray:
    d = xtx.shape[0]
    reg = np.eye(d, dtype=np.float64) * alpha
    reg[-1, -1] = 0.0
    return np.linalg.solve(xtx + reg, xty)


def huber_loss_and_grad(err: np.ndarray, delta: float) -> Tuple[float, np.ndarray]:
    """Mean Huber loss (exact L1 when delta <= 0) and dL/d(err)."""
    n = float(err.size)
    if delta <= 0.0:
        loss = float(np.abs(err).mean(dtype=np.float64))
        grad = np.sign(err).astype(np.float32) / np.float32(n)
        return loss, grad
    abs_e = np.abs(err)
    quad = abs_e <= delta
    loss = float(np.where(quad, 0.5 * (err * err) / delta, abs_e - 0.5 * delta).mean(dtype=np.float64))
    grad = np.where(quad, err / np.float32(delta), np.sign(err)).astype(np.float32) / np.float32(n)
    return loss, grad


def build_train_window_index(
    conditions: Sequence[int],
    context: int,
) -> List[Tuple[int, int, int, int]]:
    """Return list of (cond, lo, hi, n_win) strictly from train splits."""
    out = []
    for cond in conditions:
        lo, hi = adjust_condition_bounds_for_split("train", *get_condition_bounds(cond), context)
        n_win = get_num_windows(lo, hi, context)
        if n_win > 0:
            out.append((cond, lo, hi, n_win))
    return out


def eval_strip_sums(
    traces: np.ndarray,
    conditions: Sequence[int],
    split_for_cond: Dict[int, str],
    context: int,
    weights: np.ndarray,
    win_batch: int = 128,
) -> Dict[str, Tuple[float, float, int]]:
    """Return {cond_name: (abs_err_sum, sq_err_sum, count)} for a neuron strip (float32 BLAS)."""
    h = PREDICTION_WINDOW_LENGTH
    out: Dict[str, Tuple[float, float, int]] = {}
    w_lin = np.ascontiguousarray(weights[:context, :], dtype=np.float32)
    w_bias = weights[context, :].astype(np.float32)

    for cond in conditions:
        split = split_for_cond[cond]
        lo, hi = adjust_condition_bounds_for_split(split, *get_condition_bounds(cond), context)
        n_win = get_num_windows(lo, hi, context)
        z = traces[lo:hi, :].astype(np.float32, copy=False)

        abs_sum = 0.0
        sq_sum = 0.0
        cnt = 0

        for start in range(0, n_win, win_batch):
            end = min(n_win, start + win_batch)
            seg_in = z[start : end + context - 1, :]
            seg_y = z[start + context : end + context + h - 1, :]
            x_v = np.lib.stride_tricks.sliding_window_view(seg_in, context, axis=0)
            y_v = np.lib.stride_tricks.sliding_window_view(seg_y, h, axis=0)

            pred = (np.ascontiguousarray(x_v).reshape(-1, context) @ w_lin).reshape(y_v.shape)
            pred += w_bias[None, None, :]

            err = pred - y_v
            abs_sum += float(np.abs(err, dtype=np.float32).sum(dtype=np.float64))
            sq_sum += float(np.square(err, dtype=np.float32).sum(dtype=np.float64))
            cnt += err.size

        out[CONDITION_NAMES[cond]] = (abs_sum, sq_sum, cnt)
    return out


def finalize_metrics(sums: Dict[str, Tuple[float, float, int]]) -> Dict[str, object]:
    per_cond = {
        k: {"MAE": a / c, "MSE": s / c, "n_elements": c}
        for k, (a, s, c) in sums.items()
    }
    in_dist = [CONDITION_NAMES[c] for c in CONDITIONS_TRAIN]
    all_names = [CONDITION_NAMES[c] for c in CONDITIONS_TRAIN + CONDITIONS_HOLDOUT]
    summary = {
        "macro_MAE_in_dist_8": float(np.mean([per_cond[k]["MAE"] for k in in_dist])),
        "macro_MAE_all_9": float(np.mean([per_cond[k]["MAE"] for k in all_names])),
        "taxis_MAE": float(per_cond["taxis"]["MAE"]),
        "dark_MAE": float(per_cond["dark"]["MAE"]),
        "macro_MSE_in_dist_8": float(np.mean([per_cond[k]["MSE"] for k in in_dist])),
        "taxis_MSE": float(per_cond["taxis"]["MSE"]),
    }
    return {"summary": summary, "per_condition": per_cond}


def fetch_official_combined_summary(context: int) -> Dict[str, Dict[str, float]]:
    req = urllib.request.Request(COMBINED_JSON_URL, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=30) as resp:
        raw = json.loads(resp.read().decode("utf-8"))
    df = json.loads(raw) if isinstance(raw, str) else raw
    n_rows = len(df["method"])
    methods = sorted(set(df["method"].values()))
    in_dist_set = {CONDITION_NAMES[c] for c in CONDITIONS_TRAIN}
    out: Dict[str, Dict[str, float]] = {}
    for m in methods:
        by_cond: Dict[str, List[float]] = {}
        for i in range(n_rows):
            si = str(i)
            if df["method"][si] == m and df["context"][si] == context:
                c_name = df["condition"][si]
                by_cond.setdefault(c_name, []).append(float(df["MAE"][si]))
        if not by_cond:
            continue
        cond_mae = {k: float(np.mean(v)) for k, v in by_cond.items()}
        out[m] = {
            "macro_MAE_in_dist_8": float(np.mean([cond_mae[k] for k in in_dist_set if k in cond_mae])),
            "macro_MAE_all_9": float(np.mean(list(cond_mae.values()))),
            "taxis_MAE": cond_mae.get("taxis", float("nan")),
            "dark_MAE": cond_mae.get("dark", float("nan")),
        }
    return out


def run_fit_phase(memmap_path: str, work_dir: str) -> None:
    os.makedirs(work_dir, exist_ok=True)
    t0 = time.time()
    context = 256
    h = PREDICTION_WINDOW_LENGTH
    d = context + 1
    xtx_total = np.zeros((d, d), dtype=np.float64)
    xty_total = np.zeros((d, h), dtype=np.float64)
    n_train_total = 0
    total_bytes = 0

    mm = np.memmap(memmap_path, dtype="<f4", mode="w+", shape=(TOTAL_TIMESTEPS, TOTAL_NEURONS))
    sess = _make_session()
    try:
        for nc in range(NUM_N_CHUNKS):
            strip, nb = load_single_neuron_strip(nc, session=sess, max_workers=16)
            total_bytes += nb
            c0 = nc * CHUNK_N
            c1 = c0 + strip.shape[1]
            mm[:, c0:c1] = strip
            xtx_c, xty_c, n_c = accumulate_gram_exact(strip, CONDITIONS_TRAIN, "train", context)
            xtx_total += xtx_c
            xty_total += xty_c
            n_train_total += n_c
            if (nc + 1) % 35 == 0 or nc == NUM_N_CHUNKS - 1:
                print(
                    f"  [Pass 1] {nc+1}/{NUM_N_CHUNKS} strips | neurons={c1} | elapsed={time.time()-t0:.1f}s",
                    flush=True,
                )
        mm.flush()
    finally:
        if sess is not None:
            sess.close()

    t_pass1 = time.time() - t0
    w_ridge = solve_ridge(xtx_total, xty_total, 1000.0)
    np.save(os.path.join(work_dir, "w_c256_global_ridge.npy"), w_ridge)

    # Frozen exact L1 Adam fine-tuning (delta=0.0, cosine over 600 steps, frozen stop at step=500)
    t_l1_0 = time.time()
    rng = np.random.default_rng(42)
    train_specs = build_train_window_index(CONDITIONS_TRAIN, context)
    counts = np.array([s[3] for s in train_specs], dtype=np.float64)
    probs = counts / counts.sum()

    w_lin = np.array(w_ridge[:context, :], dtype=np.float32, copy=True)
    w_bias = np.array(w_ridge[context, :], dtype=np.float32, copy=True)
    m_w = np.zeros_like(w_lin)
    v_w = np.zeros_like(w_lin)
    m_b = np.zeros_like(w_bias)
    v_b = np.zeros_like(w_bias)
    beta1, beta2, eps = np.float32(0.9), np.float32(0.999), np.float32(1e-8)

    t_batch, n_batch = 32, 256
    lr_start, lr_end, weight_decay = 3e-4, 3e-5, 1e-4
    cosine_total_steps = 600
    frozen_stop_step = 500
    xs = np.empty((t_batch, n_batch, context), dtype=np.float32)
    ys = np.empty((t_batch, n_batch, h), dtype=np.float32)

    last_loss = 0.0
    for step in range(1, frozen_stop_step + 1):
        spec_idx = rng.choice(len(train_specs), size=t_batch, p=probs)
        n_idx = rng.choice(TOTAL_NEURONS, size=n_batch, replace=False)
        for i, si in enumerate(spec_idx):
            _, lo, _, n_win = train_specs[int(si)]
            w = int(rng.integers(0, n_win))
            t0_w = lo + w
            xs[i] = mm[t0_w : t0_w + context, n_idx].T
            ys[i] = mm[t0_w + context : t0_w + context + h, n_idx].T
        xb = xs.reshape(-1, context)
        yb = ys.reshape(-1, h)
        pred = xb @ w_lin + w_bias[None, :]
        err = pred - yb
        loss, d_err = huber_loss_and_grad(err, 0.0)
        last_loss = loss

        g_w = xb.T @ d_err + np.float32(weight_decay) * w_lin
        g_b = d_err.sum(axis=0)

        frac = (step - 1) / max(1, cosine_total_steps - 1)
        lr = np.float32(lr_end + 0.5 * (lr_start - lr_end) * (1.0 + np.cos(np.pi * frac)))

        m_w = beta1 * m_w + (np.float32(1.0) - beta1) * g_w
        v_w = beta2 * v_w + (np.float32(1.0) - beta2) * (g_w * g_w)
        m_b = beta1 * m_b + (np.float32(1.0) - beta1) * g_b
        v_b = beta2 * v_b + (np.float32(1.0) - beta2) * (g_b * g_b)

        bc1 = np.float32(1.0 - float(beta1) ** step)
        bc2 = np.float32(1.0 - float(beta2) ** step)
        w_lin -= lr * (m_w / bc1) / (np.sqrt(v_w / bc2) + eps)
        w_bias -= lr * (m_b / bc1) / (np.sqrt(v_b / bc2) + eps)

        if step % 100 == 0:
            print(
                f"  [L1 Adam] step={step}/{frozen_stop_step} | batch_L1={loss:.5f} | elapsed={time.time()-t_l1_0:.1f}s",
                flush=True,
            )

    t_l1 = time.time() - t_l1_0
    w_l1 = np.vstack([w_lin, w_bias[None, :]]).astype(np.float64)
    np.save(os.path.join(work_dir, "w_c256_global_l1.npy"), w_l1)

    meta = {
        "n_neurons": TOTAL_NEURONS,
        "n_chunks": NUM_N_CHUNKS,
        "n_train_neuron_windows": int(n_train_total),
        "bytes_downloaded": int(total_bytes),
        "pass1_download_and_gram_sec": round(t_pass1, 3),
        "l1_finetune_sec": round(t_l1, 3),
        "l1_steps": frozen_stop_step,
        "cosine_total_steps": cosine_total_steps,
        "last_train_batch_l1": round(last_loss, 6),
    }
    with open(os.path.join(work_dir, "fit_meta_c256_l1.json"), "w", encoding="utf-8") as f:
        json.dump(meta, f, indent=2)
    print(f"[FIT DONE] pass1={t_pass1:.1f}s | l1_500={t_l1:.1f}s | total={time.time()-t0:.1f}s", flush=True)


def _eval_chunk_range(args: Tuple[int, int, str, str]) -> Dict[str, Tuple[float, float, int]]:
    nc_start, nc_end, memmap_path, weights_path = args
    mm = np.memmap(memmap_path, dtype="<f4", mode="r", shape=(TOTAL_TIMESTEPS, TOTAL_NEURONS))
    w_l1 = np.load(weights_path)
    all_conds = list(CONDITIONS_TRAIN) + list(CONDITIONS_HOLDOUT)
    test_splits = {c: "test" for c in CONDITIONS_TRAIN}
    test_splits[3] = "test_holdout"
    acc: Dict[str, List[float]] = {CONDITION_NAMES[c]: [0.0, 0.0, 0] for c in all_conds}
    for nc in range(nc_start, nc_end):
        c0 = nc * CHUNK_N
        c1 = min(TOTAL_NEURONS, c0 + CHUNK_N)
        strip = np.array(mm[:, c0:c1], dtype=np.float32, copy=True)
        r_sums = eval_strip_sums(strip, all_conds, test_splits, 256, w_l1)
        for k, (a, s, c) in r_sums.items():
            acc[k][0] += a
            acc[k][1] += s
            acc[k][2] += c
    return {k: (v[0], v[1], int(v[2])) for k, v in acc.items()}


def run_eval_phase(memmap_path: str, work_dir: str, out_path: str, cleanup: bool, workers: int = 2) -> None:
    t0 = time.time()
    weights_path = os.path.join(work_dir, "w_c256_global_l1.npy")
    with open(os.path.join(work_dir, "fit_meta_c256_l1.json"), "r", encoding="utf-8") as f:
        meta = json.load(f)

    workers = max(1, workers)
    step = math.ceil(NUM_N_CHUNKS / workers)
    tasks = [
        (i, min(NUM_N_CHUNKS, i + step), memmap_path, weights_path)
        for i in range(0, NUM_N_CHUNKS, step)
    ]
    all_conds = list(CONDITIONS_TRAIN) + list(CONDITIONS_HOLDOUT)
    acc: Dict[str, List[float]] = {CONDITION_NAMES[c]: [0.0, 0.0, 0] for c in all_conds}

    if workers == 1:
        parts = [_eval_chunk_range(t) for t in tasks]
    else:
        with ProcessPoolExecutor(max_workers=workers) as pool:
            parts = list(pool.map(_eval_chunk_range, tasks))

    for part in parts:
        for k, (a, s, c) in part.items():
            acc[k][0] += a
            acc[k][1] += s
            acc[k][2] += c

    t_eval = time.time() - t0
    if cleanup and os.path.exists(memmap_path):
        os.remove(memmap_path)

    l1_res = finalize_metrics({k: (v[0], v[1], int(v[2])) for k, v in acc.items()})
    official_c256 = fetch_official_combined_summary(256)

    payload = {
        "stage": "fullbrain_71721_neurons_c256_global_l1_exact",
        "context": 256,
        "horizon": PREDICTION_WINDOW_LENGTH,
        "baseline": "global",
        "loss": "l1_exact",
        "warm_start": "fullbrain_ridge_alpha_1000",
        "n_params": 257 * PREDICTION_WINDOW_LENGTH,
        **meta,
        "pass2_eval_sec": round(t_eval, 3),
        "total_elapsed_sec": round(meta["pass1_download_and_gram_sec"] + meta["l1_finetune_sec"] + t_eval, 3),
        "frozen_model_test": l1_res,
        "official_combined_json_C256": official_c256,
    }
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, indent=2)

    s = l1_res["summary"]
    print(
        f"[EVAL DONE] eval={t_eval:.1f}s | total={payload['total_elapsed_sec']:.1f}s\n"
        f"  C256_global_L1_exact | in8={s['macro_MAE_in_dist_8']:.5f} | all9={s['macro_MAE_all_9']:.5f} | "
        f"dark={s['dark_MAE']:.5f} | taxis={s['taxis_MAE']:.5f}",
        flush=True,
    )


def main() -> None:
    parser = argparse.ArgumentParser(description="Standalone CPU-only ZAPBench C=256 global L1 baseline.")
    parser.add_argument("--phase", choices=["all", "fit", "eval"], default="all")
    parser.add_argument("--memmap", type=str, default=MEMMAP_DEFAULT)
    parser.add_argument("--work-dir", type=str, default=".")
    parser.add_argument("--out", type=str, default="zapbench_fullbrain_c256_l1_20261223.json")
    parser.add_argument("--workers", type=int, default=2)
    parser.add_argument("--keep-memmap", action="store_true")
    args = parser.parse_args()

    if args.phase in ("all", "fit"):
        run_fit_phase(args.memmap, args.work_dir)
    if args.phase in ("all", "eval"):
        run_eval_phase(args.memmap, args.work_dir, args.out, cleanup=not args.keep_memmap, workers=args.workers)


if __name__ == "__main__":
    main()
