#!/usr/bin/env python3
"""
Confirmatory Blind Audit Evaluation of Pre-Frozen Hypotheses H1-H4 with Holm-Bonferroni FWER <= 0.05.
"""
import json
import math
from collections import defaultdict

import numpy as np
from scipy import stats

from allen_analyze_isi_reversal import deduplicate_sweeps, wilson_ci


def holm_bonferroni(pvals):
    m = len(pvals)
    order = sorted(range(m), key=lambda i: pvals[i])
    adj = [0.0] * m
    running_max = 0.0
    for rank, idx in enumerate(order):
        val = min(1.0, pvals[idx] * (m - rank))
        running_max = max(running_max, val)
        adj[idx] = running_max
    return adj


def compute_sublinearity(split_name, base_dir="."):
    with open(f"{base_dir}/{split_name}_sweeps.json") as f:
        recs = {r["meta"]["specimen__id"]: r for r in json.load(f)}
    with open(f"{base_dir}/{split_name}_analysis.json") as f:
        ana = json.load(f)
    out = []
    for c in ana:
        if not c["eligible"]:
            continue
        sid = c["specimen__id"]
        qc = [s for s in deduplicate_sweeps(recs[sid]["sweeps"]) if -95 <= s["pre_vm_mv"] <= -40 and 0.95 <= s["step_dur_s"] <= 1.05]
        sust = [s for s in qc if s["n_spikes"] >= 5 and s["t_last_rel_s"] >= 0.50 and s["isi_ss_ms"] is not None and s["n_isis_ss"] >= 2]
        I = np.array([s["amp_pa"] for s in sust], dtype=np.float64)
        f_ss = np.array([1000.0 / s["isi_ss_ms"] for s in sust], dtype=np.float64)
        mid = len(I) // 2
        sl_lo = (f_ss[mid] - f_ss[0]) / (I[mid] - I[0]) if I[mid] > I[0] else np.nan
        sl_hi = (f_ss[-1] - f_ss[mid]) / (I[-1] - I[mid]) if I[-1] > I[mid] else np.nan
        ratio = (sl_hi / sl_lo) if (np.isfinite(sl_lo) and np.isfinite(sl_hi) and sl_lo > 0) else np.nan
        out.append({"specimen__id": sid, "donor__id": c["donor__id"], "ratio": float(ratio) if np.isfinite(ratio) else None, "sublinear": bool(np.isfinite(ratio) and ratio < 1.0)})
    return out


def eval_split_hypotheses(split_name, base_dir="."):
    with open(f"{base_dir}/{split_name}_analysis.json") as f:
        ana = json.load(f)
    elig = [c for c in ana if c["eligible"]]
    n_elig = len(elig)
    donors_elig = sorted(set(c["donor__id"] for c in elig))
    by_donor = defaultdict(list)
    for c in elig:
        by_donor[c["donor__id"]].append(c)

    k_clean = sum(1 for c in elig if c["REV_CLEAN"])
    k_clean_d = sum(1 for d in donors_elig if any(c["REV_CLEAN"] for c in by_donor[d]))
    p_h1_donor = float(stats.binomtest(k_clean_d, len(donors_elig), 0.10, alternative="less").pvalue)

    k_ceil = sum(1 for c in elig if not c["has_higher_sweep_after_min"])
    k_ceil_d = sum(1 for d in donors_elig if np.mean([0.0 if c["has_higher_sweep_after_min"] else 1.0 for c in by_donor[d]]) >= 0.5)
    p_h2_donor = float(stats.binomtest(k_ceil_d, len(donors_elig), 0.75, alternative="greater").pvalue)

    sublin_rows = compute_sublinearity(split_name, base_dir)
    valid_sr = [r for r in sublin_rows if r["ratio"] is not None and r["ratio"] > 0]
    by_d_logr = defaultdict(list)
    for r in valid_sr:
        by_d_logr[r["donor__id"]].append(math.log(r["ratio"]))
    d_logrs = np.array([float(np.mean(v)) for v in by_d_logr.values()])
    _, p_h3_donor = stats.wilcoxon(d_logrs, alternative="less")

    d_pos, d_neg = 0, 0
    for d in donors_elig:
        cs = [c for c in by_donor[d] if c["adapt_late_over_first_at_min"] is not None]
        if not cs:
            continue
        diff = np.mean([(1.0 if c["adapt_late_over_first_at_min"] >= 1.5 else 0.0) - (1.0 if c["REV_SS_10"] else 0.0) for c in cs])
        if diff > 0:
            d_pos += 1
        elif diff < 0:
            d_neg += 1
    p_h4_donor = float(stats.binomtest(d_pos, d_pos + d_neg, 0.5, alternative="greater").pvalue)

    adj = holm_bonferroni([p_h1_donor, p_h2_donor, float(p_h3_donor), p_h4_donor])
    return {"split": split_name, "n_elig_cells": n_elig, "n_elig_donors": len(donors_elig), "p_donor_holm": [round(x, 8) for x in adj], "k_clean": k_clean, "k_ceil": k_ceil, "wilson_h1": wilson_ci(k_clean, n_elig)}


if __name__ == "__main__":
    print(json.dumps({"discovery": eval_split_hypotheses("discovery"), "audit": eval_split_hypotheses("audit")}, indent=2))
