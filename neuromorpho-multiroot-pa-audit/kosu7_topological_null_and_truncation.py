#!/usr/bin/env python3
"""
Analysis 7 (Kosu 7): Exact Multi-Root Random-Forest Topological Nulls (Q=0 Yule-Harding,
Q=0.5 Random Segmental Growth, and Balanced-Stem Bound), Exact Kitagawa-Oaxaca / Shapley
Cherry-Dilution Decomposition of Partition Asymmetry, Formal Cluster-Robust & Within-Donor
Apical Truncation Contrasts, and Complete 9/9 Leave-One-Archive-Out (LOAO) Jackknife Audit.

Zero third-party dependencies: pure Python 3 stdlib + smallg_swc_gate (stdlib).
Compatible with `python3 -B -O -W error` and `--network=none` offline environments.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import math
import sys
from collections import defaultdict
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

_THIS_FILE = Path(__file__).resolve()
_SMALLG_DIR = _THIS_FILE.parent / "smallg_swc_gate"
if str(_SMALLG_DIR) not in sys.path:
    sys.path.insert(0, str(_SMALLG_DIR))

from smallg_cluster import (  # noqa: E402
    cr2_bell_mccaffrey_ols,
    exact_sign_flip_permutation,
    run_smallg_audit,
    wls_cluster_equal,
)

DEFAULT_ALLEN_CSV = _THIS_FILE.parent / "data" / "allen668_spiny_exact.csv"
DEFAULT_RUN6_CSV = _THIS_FILE.parent / "data" / "run6_neuromorpho_dis_cells.csv"
DEFAULT_OUT_JSON = _THIS_FILE.parent / "kosu7-topolojik-null-kesinti-loao.json"

SEED_RUN5 = 20261226
SEED_RUN6 = 20261227
B_WEBB = 999


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def log_binom(n: int, k: int) -> float:
    if k < 0 or k > n:
        return -math.inf
    return math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)


def _mean(vals: Sequence[float]) -> float:
    return sum(vals) / float(len(vals)) if vals else float("nan")


def _std_pop(vals: Sequence[float]) -> float:
    if not vals:
        return 0.0
    m = _mean(vals)
    return math.sqrt(sum((v - m) ** 2 for v in vals) / float(len(vals)))


def _is_true(val: object) -> bool:
    return str(val).strip().lower() in ("true", "1", "yes")


def _opt_float(val: object) -> Optional[float]:
    if val is None:
        return None
    s = str(val).strip()
    if not s or s.lower() in ("none", "nan", "na"):
        return None
    try:
        fv = float(s)
    except ValueError:
        return None
    return fv if math.isfinite(fv) else None


def _load_csv(path: Path) -> List[Dict[str, str]]:
    with path.open("r", encoding="utf-8", newline="") as fh:
        return [dict(row) for row in csv.DictReader(fh)]


class ExactMultiRootTreeNulls:
    """Exact dynamic-programming & Polya-urn closed-form topological null models.

    Models binary branching forests with R = n_roots somatic stems and B = n_bifs
    total binary bifurcations (total terminal tips M = B + R):
      1. Q = 0 (Yule-Harding Random Terminal Growth, Harding 1971; McKenzie & Steel 2000):
         Each bifurcation picks uniformly among the R + t extant terminal segments
         (R-color Polya urn with initial weights alpha_k = 1 and increment +1).
         Marginal root bifurcation count b_1 ~ DirichletMultinomial(B; 1, ..., 1):
             P(b_1 = b | B, R) = binom(B - b + R - 2, R - 2) / binom(B + R - 1, R - 1).
      2. Q = 0.5 (Van Pelt Random Segmental Growth, Van Pelt et al. 1992):
         Each bifurcation picks uniformly among all R + 2t extant (terminal + internal)
         segments across the R stems (R-color Polya urn with initial weight 1, increment +2,
         isomorphic to DirichletMultinomial(B; 1/2, ..., 1/2)).
         Within an m-tip tree, root split (r, m-r) has exact Catalan probability
             P(r, m-r) = C_{r-1} C_{m-r-1} / C_{m-1}.
      3. Balanced-Stem Yule Bound:
         Deterministic equal-stem allocation b_k in {floor(B/R), ceil(B/R)}, providing
         the homeostatic balanced-root upper bound on multi-root cherry dilution.
    """

    def __init__(self, max_tips: int = 650) -> None:
        if max_tips < 4:
            raise ValueError("max_tips must be >= 4")
        self.max_tips = max_tips
        self.s_yule: List[float] = [0.0] * (max_tips + 1)
        self.c_yule: List[float] = [0.0] * (max_tips + 1)
        self.s_seg: List[float] = [0.0] * (max_tips + 1)
        self.c_seg: List[float] = [0.0] * (max_tips + 1)
        self._log_cat: List[float] = [0.0] * (max_tips + 1)

        self.c_yule[2] = 1.0
        self.c_seg[2] = 1.0

        for b in range(1, max_tips + 1):
            self._log_cat[b] = math.lgamma(2 * b + 1) - math.lgamma(b + 2) - math.lgamma(b + 1)

        for m in range(3, max_tips + 1):
            sy = 0.0
            cy = 0.0
            inv_m2 = 1.0 / float(m - 2)
            for r in range(1, m):
                l = m - r
                ap = abs(r - l) * inv_m2
                sy += ap + self.s_yule[r] + self.s_yule[l]
                cy += self.c_yule[r] + self.c_yule[l]
            self.s_yule[m] = sy / float(m - 1)
            self.c_yule[m] = cy / float(m - 1)

            b_tot = m - 1
            log_c_tot = self._log_cat[b_tot]
            ss = 0.0
            cs = 0.0
            for r in range(1, m):
                l = m - r
                w = math.exp(self._log_cat[r - 1] + self._log_cat[l - 1] - log_c_tot)
                ap = abs(r - l) * inv_m2
                ss += w * (ap + self.s_seg[r] + self.s_seg[l])
                cs += w * (self.c_seg[r] + self.c_seg[l])
            self.s_seg[m] = ss
            self.c_seg[m] = cs

        self._cache_pa_yule: Dict[Tuple[int, int], float] = {}
        self._cache_fc_yule: Dict[Tuple[int, int], float] = {}
        self._cache_pa_seg: Dict[Tuple[int, int], float] = {}
        self._cache_fc_seg: Dict[Tuple[int, int], float] = {}

    def _ensure_capacity(self, B: int) -> None:
        if B + 2 > self.max_tips:
            raise ValueError(f"B={B} exceeds precomputed max_tips={self.max_tips}")

    def expected_pa_yule_forest(self, B: int, R: int) -> float:
        B_i, R_i = int(B), max(1, int(R))
        if B_i <= 0:
            return 0.0
        self._ensure_capacity(B_i)
        key = (B_i, R_i)
        if key in self._cache_pa_yule:
            return self._cache_pa_yule[key]
        if R_i == 1:
            val = self.s_yule[B_i + 1] / float(B_i)
        else:
            denom = log_binom(B_i + R_i - 1, R_i - 1)
            acc = 0.0
            for b in range(1, B_i + 1):
                p = math.exp(log_binom(B_i - b + R_i - 2, R_i - 2) - denom)
                acc += p * self.s_yule[b + 1]
            val = (R_i / float(B_i)) * acc
        self._cache_pa_yule[key] = val
        return val

    def expected_fcherry_yule_forest(self, B: int, R: int) -> float:
        B_i, R_i = int(B), max(1, int(R))
        if B_i <= 0:
            return 0.0
        self._ensure_capacity(B_i)
        key = (B_i, R_i)
        if key in self._cache_fc_yule:
            return self._cache_fc_yule[key]
        if R_i == 1:
            val = self.c_yule[B_i + 1] / float(B_i)
        else:
            denom = log_binom(B_i + R_i - 1, R_i - 1)
            acc = 0.0
            for b in range(1, B_i + 1):
                p = math.exp(log_binom(B_i - b + R_i - 2, R_i - 2) - denom)
                acc += p * self.c_yule[b + 1]
            val = (R_i / float(B_i)) * acc
        self._cache_fc_yule[key] = val
        return val

    @staticmethod
    def _log_dm_half_marginal(b: int, B: int, R: int) -> float:
        a1 = 0.5
        a2 = 0.5 * float(R - 1)
        log_num = (
            math.lgamma(b + a1) - math.lgamma(a1) - math.lgamma(b + 1)
            + math.lgamma(B - b + a2) - math.lgamma(a2) - math.lgamma(B - b + 1)
        )
        log_den = math.lgamma(B + a1 + a2) - math.lgamma(a1 + a2) - math.lgamma(B + 1)
        return log_num - log_den

    def expected_pa_segmental_forest(self, B: int, R: int) -> float:
        B_i, R_i = int(B), max(1, int(R))
        if B_i <= 0:
            return 0.0
        self._ensure_capacity(B_i)
        key = (B_i, R_i)
        if key in self._cache_pa_seg:
            return self._cache_pa_seg[key]
        if R_i == 1:
            val = self.s_seg[B_i + 1] / float(B_i)
        else:
            acc = 0.0
            for b in range(1, B_i + 1):
                p = math.exp(self._log_dm_half_marginal(b, B_i, R_i))
                acc += p * self.s_seg[b + 1]
            val = (R_i / float(B_i)) * acc
        self._cache_pa_seg[key] = val
        return val

    def expected_fcherry_segmental_forest(self, B: int, R: int) -> float:
        B_i, R_i = int(B), max(1, int(R))
        if B_i <= 0:
            return 0.0
        self._ensure_capacity(B_i)
        key = (B_i, R_i)
        if key in self._cache_fc_seg:
            return self._cache_fc_seg[key]
        if R_i == 1:
            val = self.c_seg[B_i + 1] / float(B_i)
        else:
            acc = 0.0
            for b in range(1, B_i + 1):
                p = math.exp(self._log_dm_half_marginal(b, B_i, R_i))
                acc += p * self.c_seg[b + 1]
            val = (R_i / float(B_i)) * acc
        self._cache_fc_seg[key] = val
        return val

    def expected_pa_balanced_yule_forest(self, B: int, R: int) -> float:
        B_i, R_i = int(B), max(1, int(R))
        if B_i <= 0:
            return 0.0
        self._ensure_capacity(B_i)
        q, rem = divmod(B_i, R_i)
        tot_s = rem * self.s_yule[q + 2] + (R_i - rem) * self.s_yule[q + 1]
        return tot_s / float(B_i)


def exact_shapley_cherry_decomposition(
    pa_vp_ap: Sequence[float],
    pa_vp_ba: Sequence[float],
    f_cherry_ap: Sequence[float],
    f_cherry_ba: Sequence[float],
) -> Tuple[List[float], List[float], List[float]]:
    """Exact Kitagawa-Oaxaca / symmetric Shapley decomposition of PA_LM = (1 - f_cherry) * PA_VP."""
    dpa_rec: List[float] = []
    sh_int: List[float] = []
    sh_che: List[float] = []
    for vp_a, vp_b, fc_a, fc_b in zip(pa_vp_ap, pa_vp_ba, f_cherry_ap, f_cherry_ba):
        wa = 1.0 - fc_a
        wb = 1.0 - fc_b
        dpa_rec.append(wa * vp_a - wb * vp_b)
        sh_int.append(0.5 * (wa + wb) * (vp_a - vp_b))
        sh_che.append((-(fc_a - fc_b)) * 0.5 * (vp_a + vp_b))
    return dpa_rec, sh_int, sh_che


def _compact_audit(
    y: Sequence[float],
    clusters: Sequence[str],
    seed: int,
    b_webb: int = B_WEBB,
    x_cov: Optional[Sequence[float]] = None,
    cov_name: str = "d_logL",
) -> Dict[str, Any]:
    cov_arg: Optional[List[float]] = None
    if x_cov is not None and len(y) >= 5 and len(set(clusters)) >= 3:
        if all(math.isfinite(v) for v in x_cov) and _std_pop(x_cov) > 1e-9:
            cov_arg = [float(v) for v in x_cov]
    g_uniq = len(set(str(c) for c in clusters))
    b_eff = int(b_webb) if g_uniq <= 20 else min(int(b_webb), 399)
    aud = run_smallg_audit(
        y=[float(v) for v in y],
        clusters=[str(c) for c in clusters],
        x_covariate=cov_arg,
        covariate_name=cov_name,
        alphas=(0.05, 0.025),
        B_webb=b_eff,
        seed=seed,
    )
    pce = aud["primary_cluster_equal"]
    wls = pce["wls_cr1_t"]
    perm = pce["exact_sign_flip"]
    webb = pce["wcb_t_webb"]
    scw = aud["secondary_cell_weighted"]["cr2_bell_mccaffrey"]
    diag = aud["diagnostics"]
    cov = aud.get("covariate_adjusted")
    under = bool(perm["power_insufficient_g_le_4"])
    out: Dict[str, Any] = {
        "n": int(diag["N"]),
        "G": int(diag["G"]),
        "status": "underpowered_g_le_4" if under else "ok",
        "hhi": float(diag["hhi"]),
        "kish_neff": float(diag["kish_neff"]),
        "ceq": float(wls["estimate"]),
        "se_wls": float(wls["se"]),
        "p_wls": float(wls["p_value"]),
        "p_perm": None if under else float(perm["p_value"]),
        "p_perm_raw": float(perm["p_value"]),
        "p_perm_min": float(perm["min_achievable_p"]),
        "b_webb_used": b_eff,
        "wcb_webb_p": float(webb["p_value"]),
        "wcb_webb_ci975": webb["cis"].get("97.5%"),
        "cell_m": float(scw["estimate"]),
        "se_cr2": float(scw["se_cr2"]),
        "df_bm": float(scw["df_bm"]),
        "p_cr2_bm": float(scw["p_cr2_bm"]),
        "cr2_ci975": scw["cis_cr2_bm"].get("97.5%"),
    }
    if cov is not None:
        out["wls_cov_a0"] = float(cov["primary_cluster_equal_wls_intercept"]["estimate"])
        out["wls_cov_p"] = float(cov["primary_cluster_equal_wls_intercept"]["p_value"])
        out["cr2_cov_a0"] = float(cov["secondary_cell_weighted_cr2_intercept"]["estimate"])
        out["cr2_cov_df_bm"] = float(cov["secondary_cell_weighted_cr2_intercept"]["df_bm"])
        out["cr2_cov_p"] = float(cov["secondary_cell_weighted_cr2_intercept"]["p_cr2_bm"])
    return out


def run_full_kosu7_audit(
    allen_csv: Path = DEFAULT_ALLEN_CSV,
    run6_csv: Path = DEFAULT_RUN6_CSV,
    b_webb: int = B_WEBB,
) -> Dict[str, Any]:
    nulls = ExactMultiRootTreeNulls(max_tips=650)

    raw_a668 = _load_csv(allen_csv)
    raw_r6 = _load_csv(run6_csv)

    # -----------------------------------------------------------------------
    # Part 1: Allen 668 (Kosu 5) Multi-Root Nulls & Formal Truncation Tests
    # -----------------------------------------------------------------------
    elig5: List[Dict[str, Any]] = []
    for r in raw_a668:
        if not _is_true(r.get("swc_ok")):
            continue
        bl = _opt_float(r.get("basal_length")) or 0.0
        al = _opt_float(r.get("apical_length")) or 0.0
        bb = int(float(r.get("basal_n_bifs") or 0))
        ab = int(float(r.get("apical_n_bifs") or 0))
        if bl > 0.0 and al > 0.0 and bb >= 3 and ab >= 3:
            rb = int(float(r.get("basal_n_roots") or 1))
            ra = int(float(r.get("apical_n_roots") or 1))
            apa = float(r["apical_partition_asymmetry"])
            bpa = float(r["basal_partition_asymmetry"])
            dpa = apa - bpa
            dlog_l = math.log10(al) - math.log10(bl)
            ny = nulls.expected_pa_yule_forest(ab, ra) - nulls.expected_pa_yule_forest(bb, rb)
            ns = nulls.expected_pa_segmental_forest(ab, ra) - nulls.expected_pa_segmental_forest(bb, rb)
            nb = nulls.expected_pa_balanced_yule_forest(ab, ra) - nulls.expected_pa_balanced_yule_forest(bb, rb)
            elig5.append({
                "specimen_id": str(r["specimen_id"]).strip(),
                "donor_id": str(r["donor_id"]).strip(),
                "species": str(r["species"]).strip(),
                "tag_apical": str(r["tag_apical"]).strip().lower(),
                "overlap_146_cell": _is_true(r.get("overlap_146_cell")),
                "overlap_146_donor": _is_true(r.get("overlap_146_donor")),
                "basal_length": bl,
                "apical_length": al,
                "basal_n_bifs": bb,
                "apical_n_bifs": ab,
                "basal_n_roots": rb,
                "apical_n_roots": ra,
                "basal_partition_asymmetry": bpa,
                "apical_partition_asymmetry": apa,
                "dpa": dpa,
                "dlogL": dlog_l,
                "null_yule": ny,
                "null_seg": ns,
                "null_bal": nb,
                "excess_yule": dpa - ny,
                "excess_seg": dpa - ns,
                "excess_bal": dpa - nb,
            })

    allen_null_results: Dict[str, Any] = {}
    for key, sp, seed_off in [("allen5_human_unseen", "human", 10), ("allen5_mouse_unseen", "mouse", 60)]:
        sub = [r for r in elig5 if r["species"] == sp and not r["overlap_146_cell"]]
        cl = [r["donor_id"] for r in sub]
        dl = [r["dlogL"] for r in sub]
        allen_null_results[key] = {
            "n_cells": len(sub),
            "n_donors": len(set(cl)),
            "mean_basal_roots": _mean([float(r["basal_n_roots"]) for r in sub]),
            "mean_apical_roots": _mean([float(r["apical_n_roots"]) for r in sub]),
            "mean_basal_bifs": _mean([float(r["basal_n_bifs"]) for r in sub]),
            "mean_apical_bifs": _mean([float(r["apical_n_bifs"]) for r in sub]),
            "mean_null_yule_shift": _mean([r["null_yule"] for r in sub]),
            "mean_null_seg_shift": _mean([r["null_seg"] for r in sub]),
            "mean_null_bal_shift": _mean([r["null_bal"] for r in sub]),
            "raw_dpa": _compact_audit([r["dpa"] for r in sub], cl, SEED_RUN5 + seed_off, b_webb, dl),
            "excess_yule_q0": _compact_audit([r["excess_yule"] for r in sub], cl, SEED_RUN5 + seed_off + 1, b_webb, dl),
            "excess_segmental_q05": _compact_audit([r["excess_seg"] for r in sub], cl, SEED_RUN5 + seed_off + 2, b_webb, dl),
            "excess_balanced_yule": _compact_audit([r["excess_bal"] for r in sub], cl, SEED_RUN5 + seed_off + 3, b_webb, dl),
        }

    truncation_audit: Dict[str, Any] = {}
    for tkey, sub in [
        (
            "human_unseen_28",
            [r for r in elig5 if r["species"] == "human" and not r["overlap_146_cell"] and r["tag_apical"] in ("intact", "truncated")],
        ),
        (
            "human_all_668_106",
            [r for r in elig5 if r["species"] == "human" and r["tag_apical"] in ("intact", "truncated")],
        ),
        (
            "mouse_unseen_233",
            [r for r in elig5 if r["species"] == "mouse" and not r["overlap_146_cell"] and r["tag_apical"] in ("intact", "truncated")],
        ),
    ]:
        y = [r["dpa"] for r in sub]
        cl = [r["donor_id"] for r in sub]
        is_intact = [1.0 if r["tag_apical"] == "intact" else 0.0 for r in sub]
        X_two = [[1.0, v] for v in is_intact]
        cr2_diff = cr2_bell_mccaffrey_ols(y, cl, X=X_two, contrast_index=1, alphas=(0.05, 0.025))
        wls_diff = wls_cluster_equal(y, cl, X=X_two, contrast_index=1, alphas=(0.05, 0.025))

        X_two_len = [[1.0, v, r["dlogL"]] for v, r in zip(is_intact, sub)]
        cr2_diff_len = cr2_bell_mccaffrey_ols(y, cl, X=X_two_len, contrast_index=1, alphas=(0.05, 0.025))

        by_donor: Dict[str, List[Dict[str, Any]]] = defaultdict(list)
        for r in sub:
            by_donor[r["donor_id"]].append(r)
        donors_both = sorted(d for d, grp in by_donor.items() if len({g["tag_apical"] for g in grp}) == 2)
        g_both = [r for r in sub if r["donor_id"] in set(donors_both)]

        within_metrics: Dict[str, Any] = {}
        if len(donors_both) >= 2:
            for mcol in (
                "dpa",
                "apical_partition_asymmetry",
                "basal_partition_asymmetry",
                "apical_length",
                "basal_length",
                "apical_n_bifs",
                "basal_n_bifs",
            ):
                pair_diffs: List[float] = []
                in_means: List[float] = []
                tr_means: List[float] = []
                for did in donors_both:
                    grp = by_donor[did]
                    mi = _mean([float(g[mcol]) for g in grp if g["tag_apical"] == "intact"])
                    mt = _mean([float(g[mcol]) for g in grp if g["tag_apical"] == "truncated"])
                    in_means.append(mi)
                    tr_means.append(mt)
                    pair_diffs.append(mi - mt)
                perm_pair = exact_sign_flip_permutation(pair_diffs, seed=SEED_RUN5)
                X_fe = [
                    [1.0 if r["donor_id"] == d else 0.0 for d in donors_both]
                    + [1.0 if r["tag_apical"] == "intact" else 0.0]
                    for r in g_both
                ]
                cr2_fe = cr2_bell_mccaffrey_ols(
                    [float(r[mcol]) for r in g_both],
                    [r["donor_id"] for r in g_both],
                    X=X_fe,
                    contrast_index=len(donors_both),
                    alphas=(0.05, 0.025),
                )
                within_metrics[mcol] = {
                    "n_discordant_donors": len(donors_both),
                    "n_discordant_cells": len(g_both),
                    "donor_mean_intact": _mean(in_means),
                    "donor_mean_truncated": _mean(tr_means),
                    "donor_paired_diff_intact_minus_trunc": _mean(pair_diffs),
                    "n_positive_donors": sum(1 for d in pair_diffs if d > 0.0),
                    "p_exact_signflip": float(perm_pair["p_value"]),
                    "min_achievable_p": float(perm_pair["min_achievable_p"]),
                    "fe_cr2_diff": float(cr2_fe["estimate"]),
                    "fe_cr2_se": float(cr2_fe["se_cr2"]),
                    "fe_cr2_df_bm": float(cr2_fe["df_bm"]),
                    "fe_cr2_p": float(cr2_fe["p_cr2_bm"]),
                    "fe_cr2_ci975": cr2_fe["cis_cr2_bm"].get("97.5%"),
                }

        truncation_audit[tkey] = {
            "n_total": len(sub),
            "G_donors": len(set(cl)),
            "n_intact": sum(1 for r in sub if r["tag_apical"] == "intact"),
            "n_truncated": sum(1 for r in sub if r["tag_apical"] == "truncated"),
            "pooled_two_group_intact_minus_trunc": {
                "cr2_diff": float(cr2_diff["estimate"]),
                "cr2_se": float(cr2_diff["se_cr2"]),
                "cr2_df_bm": float(cr2_diff["df_bm"]),
                "cr2_p": float(cr2_diff["p_cr2_bm"]),
                "cr2_ci975": cr2_diff["cis_cr2_bm"].get("97.5%"),
                "cr2_dlogL_adj_diff": float(cr2_diff_len["estimate"]),
                "cr2_dlogL_adj_p": float(cr2_diff_len["p_cr2_bm"]),
                "wls_cluster_eq_diff": float(wls_diff["estimate"]),
                "wls_se": float(wls_diff["se"]),
                "wls_df": int(wls_diff["df"]),
                "wls_p": float(wls_diff["p_value"]),
                "wls_ci975": wls_diff["cis"].get("97.5%"),
            },
            "within_donor_discordant": within_metrics,
        }

    # -----------------------------------------------------------------------
    # Part 2: Run 6 Non-Allen Shapley Decomposition, Multi-Root Nulls & LOAO
    # -----------------------------------------------------------------------
    elig6: List[Dict[str, Any]] = []
    for r in raw_r6:
        if not _is_true(r.get("eligible_paired")):
            continue
        bb = int(float(r["basal_n_bifs"]))
        ab = int(float(r["apical_n_bifs"]))
        rb = int(float(r["basal_n_roots"]))
        ra = int(float(r["apical_n_roots"]))
        tb = int(float(r["basal_n_term_11"]))
        ta = int(float(r["apical_n_term_11"]))
        dpa = float(r["delta_pa"])
        dpa_bin = float(r["delta_pa_binary"])
        dlog_l = float(r["delta_log_len"])
        vp_ba = _opt_float(r.get("basal_pa_strict_gt2"))
        vp_ap = _opt_float(r.get("apical_pa_strict_gt2"))

        fc_ba = tb / float(bb)
        fc_ap = ta / float(ab)
        ny = nulls.expected_pa_yule_forest(ab, ra) - nulls.expected_pa_yule_forest(bb, rb)
        ns = nulls.expected_pa_segmental_forest(ab, ra) - nulls.expected_pa_segmental_forest(bb, rb)
        nb = nulls.expected_pa_balanced_yule_forest(ab, ra) - nulls.expected_pa_balanced_yule_forest(bb, rb)
        f_ba_y = nulls.expected_fcherry_yule_forest(bb, rb)
        f_ap_y = nulls.expected_fcherry_yule_forest(ab, ra)

        did_raw = str(r.get("donor_id") or "").strip()
        did_clean = did_raw if did_raw and did_raw.lower() not in ("none", "nan") else ""

        elig6.append({
            "neuron_id": str(r["neuron_id"]).strip(),
            "species": str(r["species"]).strip(),
            "archive": str(r["archive"]).strip(),
            "cohort": str(r["cohort"]).strip(),
            "donor_id": did_clean,
            "donor_overlap_658": _is_true(r.get("donor_overlap_658")),
            "basal_n_bifs": bb,
            "apical_n_bifs": ab,
            "basal_n_roots": rb,
            "apical_n_roots": ra,
            "f_cherry_ba": fc_ba,
            "f_cherry_ap": fc_ap,
            "df_cherry": fc_ap - fc_ba,
            "basal_pa_strict_gt2": vp_ba,
            "apical_pa_strict_gt2": vp_ap,
            "dpa_vp_strict_gt2": (vp_ap - vp_ba) if (vp_ap is not None and vp_ba is not None) else None,
            "delta_pa": dpa,
            "delta_pa_binary": dpa_bin,
            "delta_log_len": dlog_l,
            "null_yule": ny,
            "null_seg": ns,
            "null_bal": nb,
            "excess_yule": dpa - ny,
            "excess_seg": dpa - ns,
            "excess_bal": dpa - nb,
            "f_ba_yule": f_ba_y,
            "f_ap_yule": f_ap_y,
            "excess_f_ba": fc_ba - f_ba_y,
            "excess_f_ap": fc_ap - f_ap_y,
        })

    h_conf = [r for r in elig6 if r["species"] == "human" and r["cohort"] == "CONFIRMATORY"]
    h_dver = [r for r in h_conf if r["donor_id"] != ""]
    h_zov = [r for r in h_dver if not r["donor_overlap_658"]]
    m_conf = [r for r in elig6 if r["species"] == "mouse" and r["cohort"] == "CONFIRMATORY"]

    run6_null_and_shapley: Dict[str, Any] = {}
    for ckey_name, sub, cl_col, seed_off in [
        ("run6_human_confirmatory_archive", h_conf, "archive", 0),
        ("run6_human_donor_verified", h_dver, "donor_id", 20),
        ("run6_human_zero_donor_overlap", h_zov, "donor_id", 40),
        ("run6_mouse_confirmatory_archive", m_conf, "archive", 60),
    ]:
        cl_all = [str(r[cl_col]) for r in sub]
        dl_all = [r["delta_log_len"] for r in sub]

        n_all_cherry_ba = sum(1 for r in sub if r["basal_pa_strict_gt2"] is None)
        n_all_cherry_ap = sum(1 for r in sub if r["apical_pa_strict_gt2"] is None)
        sub_vp = [r for r in sub if r["basal_pa_strict_gt2"] is not None and r["apical_pa_strict_gt2"] is not None]
        cl_vp = [str(r[cl_col]) for r in sub_vp]
        dl_vp = [r["delta_log_len"] for r in sub_vp]

        dpa_rec, sh_int, sh_che = exact_shapley_cherry_decomposition(
            [float(r["apical_pa_strict_gt2"]) for r in sub_vp],
            [float(r["basal_pa_strict_gt2"]) for r in sub_vp],
            [r["f_cherry_ap"] for r in sub_vp],
            [r["f_cherry_ba"] for r in sub_vp],
        )
        max_alg_err = max(abs(a - (b + c)) for a, b, c in zip(dpa_rec, sh_int, sh_che))
        max_bin_err = max(
            abs(r["delta_pa_binary"] - (b + c)) for r, b, c in zip(sub_vp, sh_int, sh_che)
        )

        aud_lm_vp = _compact_audit([r["delta_pa"] for r in sub_vp], cl_vp, SEED_RUN6 + seed_off + 4, b_webb)
        aud_vp = _compact_audit([float(r["dpa_vp_strict_gt2"]) for r in sub_vp], cl_vp, SEED_RUN6 + seed_off + 5, b_webb, dl_vp)
        aud_sh_int = _compact_audit(sh_int, cl_vp, SEED_RUN6 + seed_off + 6, b_webb)
        aud_sh_che = _compact_audit(sh_che, cl_vp, SEED_RUN6 + seed_off + 7, b_webb)

        ceq_total_vp = aud_sh_int["ceq"] + aud_sh_che["ceq"]
        share_cherry_ceq = (aud_sh_che["ceq"] / ceq_total_vp) if abs(ceq_total_vp) > 1e-12 else float("nan")

        run6_null_and_shapley[ckey_name] = {
            "n_cells": len(sub),
            "G_clusters": len(set(cl_all)),
            "mean_basal_roots": _mean([float(r["basal_n_roots"]) for r in sub]),
            "mean_apical_roots": _mean([float(r["apical_n_roots"]) for r in sub]),
            "mean_basal_bifs": _mean([float(r["basal_n_bifs"]) for r in sub]),
            "mean_apical_bifs": _mean([float(r["apical_n_bifs"]) for r in sub]),
            "mean_f_cherry_basal": _mean([r["f_cherry_ba"] for r in sub]),
            "mean_f_cherry_apical": _mean([r["f_cherry_ap"] for r in sub]),
            "mean_f_cherry_basal_yule_null": _mean([r["f_ba_yule"] for r in sub]),
            "mean_f_cherry_apical_yule_null": _mean([r["f_ap_yule"] for r in sub]),
            "mean_null_yule_shift": _mean([r["null_yule"] for r in sub]),
            "mean_null_seg_shift": _mean([r["null_seg"] for r in sub]),
            "mean_null_bal_shift": _mean([r["null_bal"] for r in sub]),
            "raw_dpa": _compact_audit([r["delta_pa"] for r in sub], cl_all, SEED_RUN6 + seed_off, b_webb, dl_all),
            "excess_yule_q0": _compact_audit([r["excess_yule"] for r in sub], cl_all, SEED_RUN6 + seed_off + 1, b_webb, dl_all),
            "excess_segmental_q05": _compact_audit([r["excess_seg"] for r in sub], cl_all, SEED_RUN6 + seed_off + 2, b_webb, dl_all),
            "excess_balanced_yule": _compact_audit([r["excess_bal"] for r in sub], cl_all, SEED_RUN6 + seed_off + 3, b_webb, dl_all),
            "cherry_excess_basal_vs_yule": _compact_audit(
                [r["excess_f_ba"] for r in sub], cl_all, SEED_RUN6 + seed_off + 8, b_webb
            ),
            "cherry_excess_apical_vs_yule": _compact_audit(
                [r["excess_f_ap"] for r in sub], cl_all, SEED_RUN6 + seed_off + 9, b_webb
            ),
            "shapley_van_pelt_decomposition": {
                "n_valid_dual_interior": len(sub_vp),
                "G_valid": len(set(cl_vp)),
                "n_excluded_all_cherry_basal": n_all_cherry_ba,
                "n_excluded_all_cherry_apical": n_all_cherry_ap,
                "max_algebraic_identity_error": max_alg_err,
                "max_binary_pa_reconstruction_error": max_bin_err,
                "cherry_dilution_share_of_ceq": share_cherry_ceq,
                "lm_dpa_on_valid_subset": aud_lm_vp,
                "van_pelt_strict_gt2_dpa": aud_vp,
                "shapley_component_A_interior": aud_sh_int,
                "shapley_component_B_cherry_dilution": aud_sh_che,
            },
        }

    archives_sorted = sorted({r["archive"] for r in h_conf})
    human_archive_profiles: List[Dict[str, Any]] = []
    loao_jackknife: List[Dict[str, Any]] = []
    for idx, arch in enumerate(archives_sorted):
        grp = [r for r in h_conf if r["archive"] == arch]
        sub_rem = [r for r in h_conf if r["archive"] != arch]
        cl_rem = [r["archive"] for r in sub_rem]
        dl_rem = [r["delta_log_len"] for r in sub_rem]
        vp_vals = [float(r["dpa_vp_strict_gt2"]) for r in grp if r["dpa_vp_strict_gt2"] is not None]

        human_archive_profiles.append({
            "archive": arch,
            "n_cells": len(grp),
            "share_of_human_conf": len(grp) / float(len(h_conf)),
            "mean_basal_roots": _mean([float(r["basal_n_roots"]) for r in grp]),
            "mean_basal_bifs": _mean([float(r["basal_n_bifs"]) for r in grp]),
            "mean_apical_bifs": _mean([float(r["apical_n_bifs"]) for r in grp]),
            "mean_f_cherry_basal": _mean([r["f_cherry_ba"] for r in grp]),
            "mean_f_cherry_apical": _mean([r["f_cherry_ap"] for r in grp]),
            "mean_lm_dpa": _mean([r["delta_pa"] for r in grp]),
            "mean_vp_strict_gt2_dpa": _mean(vp_vals),
            "mean_yule_null_shift": _mean([r["null_yule"] for r in grp]),
            "mean_yule_excess_dpa": _mean([r["excess_yule"] for r in grp]),
        })

        aud_rem_raw = _compact_audit([r["delta_pa"] for r in sub_rem], cl_rem, SEED_RUN6 + 100 + idx, b_webb, dl_rem)
        aud_rem_exc = _compact_audit([r["excess_yule"] for r in sub_rem], cl_rem, SEED_RUN6 + 120 + idx, b_webb)
        loao_jackknife.append({
            "dropped_archive": arch,
            "n_dropped": len(grp),
            "dropped_archive_mean_dpa": _mean([r["delta_pa"] for r in grp]),
            "remaining_n": len(sub_rem),
            "remaining_G": len(set(cl_rem)),
            "raw_dpa": aud_rem_raw,
            "excess_yule_q0": aud_rem_exc,
        })

    n_loao_raw_pass_perm_025 = sum(
        1 for row in loao_jackknife if row["raw_dpa"]["p_perm"] is not None and row["raw_dpa"]["p_perm"] <= 0.025
    )
    n_loao_raw_pass_cr2_025 = sum(1 for row in loao_jackknife if row["raw_dpa"]["p_cr2_bm"] <= 0.025)
    n_loao_exc_pass_perm_025 = sum(
        1 for row in loao_jackknife if row["excess_yule_q0"]["p_perm"] is not None and row["excess_yule_q0"]["p_perm"] <= 0.025
    )

    return {
        "schema_version": "neuromorpho-kosu7-v1.2.0",
        "bonferroni_alpha_two_sided": 0.025,
        "seeds": {"run5": SEED_RUN5, "run6": SEED_RUN6},
        "b_webb": int(b_webb),
        "inputs": {
            "allen668_spiny_exact_csv": {
                "path": f"data/{allen_csv.name}",
                "bytes": int(allen_csv.stat().st_size),
                "sha256": sha256_file(allen_csv),
            },
            "run6_neuromorpho_dis_cells_csv": {
                "path": f"data/{run6_csv.name}",
                "bytes": int(run6_csv.stat().st_size),
                "sha256": sha256_file(run6_csv),
            },
        },
        "null_model_reference_constants": {
            "yule_pa_m4": nulls.s_yule[4] / 3.0,
            "yule_pa_m200": nulls.s_yule[200] / 199.0,
            "yule_cherries_m10": nulls.c_yule[10],
            "segmental_pa_m4": nulls.s_seg[4] / 3.0,
            "segmental_pa_m200": nulls.s_seg[200] / 199.0,
            "segmental_cherries_m10": nulls.c_seg[10],
        },
        "allen668_topological_null_audit": allen_null_results,
        "allen668_formal_truncation_audit": truncation_audit,
        "run6_topological_null_and_shapley_audit": run6_null_and_shapley,
        "human_9_archive_profiles": human_archive_profiles,
        "human_loao_9_of_9_jackknife": {
            "n_archives": 9,
            "raw_dpa_pass_perm_alpha025_count": n_loao_raw_pass_perm_025,
            "raw_dpa_pass_cr2_alpha025_count": n_loao_raw_pass_cr2_025,
            "excess_yule_pass_perm_alpha025_count": n_loao_exc_pass_perm_025,
            "rows": loao_jackknife,
        },
    }


def _print_summary(res: Dict[str, Any]) -> None:
    print("=== KOSU 7: MULTI-ROOT TOPOLOGICAL NULLS, SHAPLEY CHERRY DECOMPOSITION, TRUNCATION FE & 9/9 LOAO ===")
    print("1) Multi-Root Forest Nulls & Excess dPA (Bonferroni alpha = 0.025):")
    for sec_key, sec in [
        ("Allen5_Human_UNSEEN", res["allen668_topological_null_audit"]["allen5_human_unseen"]),
        ("Allen5_Mouse_UNSEEN", res["allen668_topological_null_audit"]["allen5_mouse_unseen"]),
        ("Run6_Human_CONF_Arch", res["run6_topological_null_and_shapley_audit"]["run6_human_confirmatory_archive"]),
        ("Run6_Human_DonorVer", res["run6_topological_null_and_shapley_audit"]["run6_human_donor_verified"]),
        ("Run6_Mouse_CONF_Arch", res["run6_topological_null_and_shapley_audit"]["run6_mouse_confirmatory_archive"]),
    ]:
        r_raw = sec["raw_dpa"]
        r_yul = sec["excess_yule_q0"]
        r_seg = sec["excess_segmental_q05"]
        r_bal = sec["excess_balanced_yule"]
        print(
            f"  {sec_key:22s} | raw ceq={r_raw['ceq']:+.4f} (p={r_raw['p_perm']}) "
            f"| Yule-exc={r_yul['ceq']:+.4f} (p={r_yul['p_perm']}) "
            f"| Seg-exc={r_seg['ceq']:+.4f} (p={r_seg['p_perm']}) "
            f"| Bal-exc={r_bal['ceq']:+.4f} (p={r_bal['p_perm']})"
        )

    print("\n2) Exact Shapley Decomposition (LM dPA == Interior VP + Cherry Dilution):")
    for k in ("run6_human_confirmatory_archive", "run6_human_donor_verified", "run6_mouse_confirmatory_archive"):
        sh = res["run6_topological_null_and_shapley_audit"][k]["shapley_van_pelt_decomposition"]
        print(
            f"  {k:32s} | valid={sh['n_valid_dual_interior']} (all-cherry ba={sh['n_excluded_all_cherry_basal']}) "
            f"| VP_gt2 ceq={sh['van_pelt_strict_gt2_dpa']['ceq']:+.4f} (p={sh['van_pelt_strict_gt2_dpa']['p_perm']}) "
            f"| (A)Int={sh['shapley_component_A_interior']['ceq']:+.4f} "
            f"| (B)Cherry={sh['shapley_component_B_cherry_dilution']['ceq']:+.4f} "
            f"(share={100.0 * sh['cherry_dilution_share_of_ceq']:.1f}%, err={sh['max_algebraic_identity_error']:.2e})"
        )

    print("\n3) Allen 668 Formal Truncation Tests (intact - truncated):")
    for tk in ("human_unseen_28", "human_all_668_106"):
        tr = res["allen668_formal_truncation_audit"][tk]
        pg = tr["pooled_two_group_intact_minus_trunc"]
        wd = tr["within_donor_discordant"].get("dpa", {})
        print(
            f"  {tk:20s} | pooled CR2={pg['cr2_diff']:+.4f} (p={pg['cr2_p']:.4f}), "
            f"WLS={pg['wls_cluster_eq_diff']:+.4f} (p={pg['wls_p']:.4f}) "
            f"| within-donor G_both={wd.get('n_discordant_donors')}: "
            f"pair_diff={wd.get('donor_paired_diff_intact_minus_trunc', float('nan')):+.4f} "
            f"(p_signflip={wd.get('p_exact_signflip')}, FE_CR2_p={wd.get('fe_cr2_p')})"
        )

    lo = res["human_loao_9_of_9_jackknife"]
    print(
        f"\n4) Human 9/9 LOAO Jackknife: raw p_perm<=0.025 in {lo['raw_dpa_pass_perm_alpha025_count']}/9 drops; "
        f"CR2 p<=0.025 in {lo['raw_dpa_pass_cr2_alpha025_count']}/9 drops (Lewis-drop reconciles ceq & CR2)."
    )


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(
        description="Kosu 7: Multi-root topological nulls, Shapley cherry decomposition, formal truncation FE & 9/9 LOAO."
    )
    ap.add_argument("--from-allen-csv", type=str, default=str(DEFAULT_ALLEN_CSV))
    ap.add_argument("--from-run6-csv", type=str, default=str(DEFAULT_RUN6_CSV))
    ap.add_argument("--b-webb", type=int, default=B_WEBB)
    ap.add_argument("--out-json", type=str, default=str(DEFAULT_OUT_JSON))
    args = ap.parse_args(argv)

    allen_p = Path(args.from_allen_csv)
    run6_p = Path(args.from_run6_csv)
    if not allen_p.exists() or not run6_p.exists():
        print(f"HATA: Girdi CSV bulunamadi: allen={allen_p.exists()}, run6={run6_p.exists()}", file=sys.stderr)
        return 2

    res = run_full_kosu7_audit(allen_csv=allen_p, run6_csv=run6_p, b_webb=args.b_webb)
    _print_summary(res)

    if args.out_json:
        out_p = Path(args.out_json)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(json.dumps(res, indent=2, ensure_ascii=False), encoding="utf-8")
        print(f"\nJSON makbuz yazildi: {out_p} (sha256={sha256_file(out_p)})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
