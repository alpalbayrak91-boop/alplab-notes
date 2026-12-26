#!/usr/bin/env python3
"""
Pişmanlık Tersinmesi 2x2 (Varsayılan-Eşleme x Belirsizlik + Atanmış Kontrol) Analiz ve Güç Betiği
=================================================================================================
Sürüm 1.0.0 (Pre-Frozen Analiz Hattı v1.4 — S6 Tobit Boltzmann vs. top-1/top-2 Model Karşılaştırması)
Bağımlılıklar: Python 3.9+, numpy, scipy (standart kütüphane + numpy/scipy).

Birincil Doğrulayıcı Aile (m=4, Holm-Bonferroni alpha_aile=0.05, alpha_min=0.0125) — TÜMÜ KOŞULSUZ / NEDENSEL (DEĞİŞMEDİ):
  P1 (T1_choice_EQ):          Havuzlanmış STD_EQ+REV_EQ (2*n_cell), P(SWITCH) != 0.50 (binom) — saf varsayılan/eylemsizlik etkisi (t=0)
  P2 (T2_choice_REV_ASYM):    REV_ASYM (n_cell), P(SWITCH) != 0.50 (binom) — çelişen öngörüler (t=0) [DARBOĞAZ]
  P3 (T3_mapping_x_unc_ITT):  4 hücre (4*n_cell) Tip-III 2x2 Eşleme x Belirsizlik etkileşimi (Delta_R ITT; saf failiyet değil)
  P4 (T4_assigned_unc):       BONUS_ASSIGNED turu (rastgele Low-sigma vs High-sigma, sıfır seçim) — saf K1 belirsizlik etkisi (Delta_R)

İkincil / Nedensel Olmayan, Güçsüz veya Keşifsel Testler (Birincil Aileyi Büyütmez):
  S1..S4:                     Rev. 3 ile aynı (kendi-seçimli K1-yetersizlik, güçsüz TOST, REV_ASYM SW/ST, X_c<0 çarpıştırıcı).
  S5 (H5_resp_dissociation):  Sorumluluk VAS (resp_t0p, resp_t1, delta_resp).
  S6 (Boltzmann_vs_TopK):     BONUS_ASSIGNED üzerinde sansürlü Gauss (Tobit, [0,100]) gözlem olabilirliği ile
                              Boltzmann vs. top-1 vs. top-2 karşılaştırması (BIC + aynı 80/20 held-out log-loss + beta_hat).
                              Deterministik top-k'daki sıfır olasılık / sonsuz log-loss tuzağı, eğitim kümesinde tahmin edilen
                              ortak gözlem gürültüsü (sigma >= 1.0) ve [0,100] Tobit sansürlemesiyle giderilir.

Kullanım:
  python3 pismanlik_2x2_analiz.py --power-only --mc-reps 4000 --seed 20261224
  python3 pismanlik_2x2_analiz.py --model-recovery --seed 20261224
  python3 pismanlik_2x2_analiz.py --demo --n-per-cell 244 --seed 20261224
  python3 pismanlik_2x2_analiz.py --participants participants.csv --trials trials.csv --out-json sonuc.json
"""
from __future__ import annotations

import argparse
import csv
import json
import math
import sys
from pathlib import Path
from typing import Any, Dict, List, Tuple

import numpy as np
from scipy import optimize, stats


REQUIRED_PARTICIPANT_COLS = {
    "participant_id",
    "study_wave",
    "condition_cell",
    "agency_arm",
    "uncertainty_arm",
    "exposure_n_arm",
    "comp_check_attempts",
    "comp_check_passed",
    "iri_attention_passed",
    "duration_sec",
    "mc_agency_resp",
    "mc_unpred_default",
    "mc_unpred_alt",
    "mc_default_recommend",
}

REQUIRED_TRIAL_COLS = {
    "participant_id",
    "trial_type",
    "sigma_default",
    "sigma_alt",
    "choice_action",
    "sigma_chosen",
    "sigma_foregone",
    "draw_chosen_t0p",
    "draw_foregone_t0p",
    "regret_t0p",
    "regret_t1",
    "resp_t0p",
    "resp_t1",
}

VALID_CELLS = {"STD_ASYM", "REV_ASYM", "STD_EQ", "REV_EQ"}
S6_CANDIDATES = ("boltzmann", "top1", "top2")


def parse_bool(val: Any) -> bool:
    if isinstance(val, bool):
        return val
    return str(val).strip().lower() in {"1", "true", "yes", "evet"}


def holm_bonferroni(p_values: Dict[str, float]) -> Dict[str, float]:
    """Holm-Bonferroni step-down adjusted p-values."""
    items = sorted(p_values.items(), key=lambda kv: kv[1])
    m = len(items)
    adjusted: Dict[str, float] = {}
    running_max = 0.0
    for i, (name, p) in enumerate(items):
        adj = min(1.0, p * (m - i))
        running_max = max(running_max, adj)
        adjusted[name] = running_max
    return adjusted


def welch_t_and_d(x: np.ndarray, y: np.ndarray) -> Dict[str, float]:
    """Two-sample Welch t-test + Hedges' g."""
    nx, ny = len(x), len(y)
    if nx < 2 or ny < 2:
        return {"nx": nx, "ny": ny, "diff": float("nan"), "t": float("nan"), "p": float("nan"), "d": float("nan"), "hedges_g": float("nan")}
    mx, my = float(np.mean(x)), float(np.mean(y))
    vx, vy = float(np.var(x, ddof=1)), float(np.var(y, ddof=1))
    res = stats.ttest_ind(x, y, equal_var=False)
    sp = math.sqrt(((nx - 1) * vx + (ny - 1) * vy) / (nx + ny - 2))
    d = (mx - my) / sp if sp > 0 else 0.0
    J = 1.0 - 3.0 / (4.0 * (nx + ny - 2) - 1.0)
    return {
        "nx": int(nx),
        "ny": int(ny),
        "mean_x": mx,
        "mean_y": my,
        "diff": mx - my,
        "t": float(res.statistic),
        "df": float(res.df) if hasattr(res, "df") else float(nx + ny - 2),
        "p": float(res.pvalue),
        "d": d,
        "hedges_g": d * J,
    }


def tost_two_sample(x: np.ndarray, y: np.ndarray, sesoi_d: float = 0.20, alpha: float = 0.05) -> Dict[str, Any]:
    """Two One-Sided Tests (TOST) for equivalence within [-sesoi_d, +sesoi_d] in SD units."""
    nx, ny = len(x), len(y)
    if nx < 2 or ny < 2:
        return {"equivalent": False, "p_tost": float("nan")}
    mx, my = float(np.mean(x)), float(np.mean(y))
    vx, vy = float(np.var(x, ddof=1)), float(np.var(y, ddof=1))
    sp = math.sqrt(((nx - 1) * vx + (ny - 1) * vy) / (nx + ny - 2))
    se = math.sqrt(vx / nx + vy / ny)
    df = (vx / nx + vy / ny) ** 2 / ((vx / nx) ** 2 / (nx - 1) + (vy / ny) ** 2 / (ny - 1))
    bound = sesoi_d * sp
    diff = mx - my
    t_lower = (diff - (-bound)) / se
    t_upper = (diff - bound) / se
    p_lower = float(1.0 - stats.t.cdf(t_lower, df))
    p_upper = float(stats.t.cdf(t_upper, df))
    p_tost = max(p_lower, p_upper)
    return {
        "sesoi_d": sesoi_d,
        "bound_raw": bound,
        "diff": diff,
        "p_lower": p_lower,
        "p_upper": p_upper,
        "p_tost": p_tost,
        "equivalent": bool(p_tost < alpha),
    }


def anova_2x2_between(cell_arrays: Dict[str, np.ndarray]) -> Dict[str, Dict[str, float]]:
    """Type-III (unweighted cell means) 2x2 between-subjects ANOVA."""
    keys = ["STD_EQ", "STD_ASYM", "REV_EQ", "REV_ASYM"]
    ns = {k: len(cell_arrays[k]) for k in keys}
    if any(n < 2 for n in ns.values()):
        raise ValueError(f"Her hücrede en az 2 gözlem gerekir; mevcut: {ns}")
    means = {k: float(np.mean(cell_arrays[k])) for k in keys}
    ss_err = sum(float(np.sum((cell_arrays[k] - means[k]) ** 2)) for k in keys)
    df_err = sum(ns.values()) - 4
    ms_err = ss_err / df_err

    def contrast_f(weights: Dict[str, float]) -> Dict[str, float]:
        est = sum(weights[k] * means[k] for k in keys)
        var_est = ms_err * sum((weights[k] ** 2) / ns[k] for k in keys)
        f_val = (est ** 2) / var_est if var_est > 0 else 0.0
        p_val = float(1.0 - stats.f.cdf(f_val, 1, df_err))
        eta_p2 = f_val / (f_val + df_err)
        return {"estimate": est, "F": float(f_val), "df1": 1, "df2": int(df_err), "p": p_val, "partial_eta2": float(eta_p2)}

    return {
        "main_mapping_STD_minus_REV": contrast_f({"STD_EQ": 0.5, "STD_ASYM": 0.5, "REV_EQ": -0.5, "REV_ASYM": -0.5}),
        "main_uncertainty_ASYM_minus_EQ": contrast_f({"STD_EQ": -0.5, "STD_ASYM": 0.5, "REV_EQ": -0.5, "REV_ASYM": 0.5}),
        "interaction_Mapping_x_Uncertainty_ITT": contrast_f({"STD_EQ": -1.0, "STD_ASYM": 1.0, "REV_EQ": 1.0, "REV_ASYM": -1.0}),
        "ms_err": {"value": float(ms_err), "df_err": int(df_err)},
    }


def cf_boltzmann_matrix(Y: np.ndarray, beta: float) -> np.ndarray:
    z = beta * Y
    z = z - np.max(z, axis=1, keepdims=True)
    w = np.exp(z)
    return np.sum(w * Y, axis=1) / np.sum(w, axis=1)


def cf_topk_matrix(Y: np.ndarray, k: int) -> np.ndarray:
    part = np.partition(Y, Y.shape[1] - k, axis=1)[:, -k:]
    return np.mean(part, axis=1)


def tobit_nll(r: np.ndarray, mu: np.ndarray, sigma: float) -> float:
    """
    Proper censored Gaussian (Tobit) negative log-likelihood on [0, 100].
    Resolves deterministic top-k zero-probability / infinite log-loss traps via
    explicit observation noise sigma >= 1.0 and boundary censoring (logcdf/logsf).
    """
    sig = max(float(sigma), 1.0)
    lo = r <= 0.0
    hi = r >= 100.0
    mid = (~lo) & (~hi)
    nll = np.zeros_like(r, dtype=float)
    if np.any(mid):
        nll[mid] = -stats.norm.logpdf(r[mid], loc=mu[mid], scale=sig)
    if np.any(lo):
        nll[lo] = -stats.norm.logcdf((0.0 - mu[lo]) / sig)
    if np.any(hi):
        nll[hi] = -stats.norm.logsf((100.0 - mu[hi]) / sig)
    return float(np.sum(nll))


def fit_s6_candidate(model_name: str, x_c: np.ndarray, Y: np.ndarray, r1: np.ndarray, kappa: float = 2.25) -> Dict[str, Any]:
    u0 = np.where(x_c >= 0.0, x_c, kappa * x_c)
    if model_name in ("top1", "top2"):
        k = 1 if model_name == "top1" else 2
        cf = cf_topk_matrix(Y, k)

        def obj(gamma: float) -> float:
            g = float(gamma)
            if g < 0.0 or g > 2.0:
                return 1e12
            feat = np.maximum(0.0, cf - g * u0)
            X = np.column_stack([np.ones_like(feat), feat])
            coef, _, _, _ = np.linalg.lstsq(X, r1, rcond=None)
            mu = X @ coef
            sig = max(float(np.std(r1 - np.clip(mu, 0.0, 100.0), ddof=1)), 1.0)
            return tobit_nll(r1, mu, sig)

        res = optimize.minimize_scalar(obj, bounds=(0.0, 2.0), method="bounded")
        g_hat = float(res.x)
        feat = np.maximum(0.0, cf - g_hat * u0)
        X = np.column_stack([np.ones_like(feat), feat])
        coef, _, _, _ = np.linalg.lstsq(X, r1, rcond=None)
        mu = X @ coef
        s_res = optimize.minimize_scalar(lambda s: tobit_nll(r1, mu, s), bounds=(1.0, 50.0), method="bounded")
        sig_hat = float(s_res.x)
        nll_tr = float(s_res.fun)
        n_params = 4
        return {
            "model": model_name,
            "a": float(coef[0]),
            "b": float(coef[1]),
            "gamma": g_hat,
            "beta": None,
            "sigma": sig_hat,
            "nll_train": nll_tr,
            "bic": 2.0 * nll_tr + n_params * math.log(len(r1)),
        }

    def obj_b(params: Tuple[float, float]) -> float:
        beta, g = float(params[0]), float(params[1])
        if beta < 0.0 or beta > 6.0 or g < 0.0 or g > 2.0:
            return 1e12
        cf = cf_boltzmann_matrix(Y, beta)
        feat = np.maximum(0.0, cf - g * u0)
        X = np.column_stack([np.ones_like(feat), feat])
        coef, _, _, _ = np.linalg.lstsq(X, r1, rcond=None)
        mu = X @ coef
        sig = max(float(np.std(r1 - np.clip(mu, 0.0, 100.0), ddof=1)), 1.0)
        return tobit_nll(r1, mu, sig)

    best_val, best_p = 1e18, (0.5, 0.55)
    for b0 in (0.1, 0.4, 1.0, 2.0, 4.0):
        v = obj_b((b0, 0.55))
        if v < best_val:
            best_val, best_p = v, (b0, 0.55)
    res = optimize.minimize(obj_b, best_p, method="Nelder-Mead", options={"maxiter": 250})
    b_hat = float(np.clip(res.x[0], 0.0, 6.0))
    g_hat = float(np.clip(res.x[1], 0.0, 2.0))
    cf = cf_boltzmann_matrix(Y, b_hat)
    feat = np.maximum(0.0, cf - g_hat * u0)
    X = np.column_stack([np.ones_like(feat), feat])
    coef, _, _, _ = np.linalg.lstsq(X, r1, rcond=None)
    mu = X @ coef
    s_res = optimize.minimize_scalar(lambda s: tobit_nll(r1, mu, s), bounds=(1.0, 50.0), method="bounded")
    sig_hat = float(s_res.x)
    nll_tr = float(s_res.fun)
    n_params = 5
    return {
        "model": "boltzmann",
        "a": float(coef[0]),
        "b": float(coef[1]),
        "gamma": g_hat,
        "beta": b_hat,
        "sigma": sig_hat,
        "nll_train": nll_tr,
        "bic": 2.0 * nll_tr + n_params * math.log(len(r1)),
    }


def eval_s6_heldout_logloss(fit: Dict[str, Any], x_c: np.ndarray, Y: np.ndarray, r1: np.ndarray, kappa: float = 2.25) -> float:
    u0 = np.where(x_c >= 0.0, x_c, kappa * x_c)
    if fit["model"] == "top1":
        cf = cf_topk_matrix(Y, 1)
    elif fit["model"] == "top2":
        cf = cf_topk_matrix(Y, 2)
    else:
        cf = cf_boltzmann_matrix(Y, fit["beta"])
    mu = fit["a"] + fit["b"] * np.maximum(0.0, cf - fit["gamma"] * u0)
    return tobit_nll(r1, mu, fit["sigma"]) / len(r1)


def compare_s6_models(x_c: np.ndarray, Y: np.ndarray, r1: np.ndarray, seed: int = 20261224) -> Dict[str, Any]:
    """Fit Boltzmann, top-1, and top-2 on the exact same 80/20 train/test split and report BIC + held-out Tobit log-loss."""
    n = len(r1)
    rng = np.random.default_rng(seed)
    perm = rng.permutation(n)
    n_tr = int(0.8 * n)
    idx_tr, idx_te = perm[:n_tr], perm[n_tr:]

    fits_tr = {c: fit_s6_candidate(c, x_c[idx_tr], Y[idx_tr], r1[idx_tr]) for c in S6_CANDIDATES}
    ho_logloss = {c: round(eval_s6_heldout_logloss(fits_tr[c], x_c[idx_te], Y[idx_te], r1[idx_te]), 4) for c in S6_CANDIDATES}
    fits_full = {c: fit_s6_candidate(c, x_c, Y, r1) for c in S6_CANDIDATES}
    bic_full = {c: round(fits_full[c]["bic"], 2) for c in S6_CANDIDATES}

    return {
        "n_obs": int(n),
        "n_train": int(n_tr),
        "n_test": int(n - n_tr),
        "bic_full": bic_full,
        "winner_bic": min(S6_CANDIDATES, key=lambda c: bic_full[c]),
        "heldout_tobit_logloss": ho_logloss,
        "winner_heldout_logloss": min(S6_CANDIDATES, key=lambda c: ho_logloss[c]),
        "boltzmann_full_fit": {
            "beta_hat_task_usd_inv": round(float(fits_full["boltzmann"]["beta"]), 4),
            "gamma_hat": round(float(fits_full["boltzmann"]["gamma"]), 4),
            "sigma_hat": round(float(fits_full["boltzmann"]["sigma"]), 3),
        },
    }


def apply_exclusions(participants: List[Dict[str, Any]], trials: List[Dict[str, Any]]) -> Tuple[List[Dict[str, Any]], List[Dict[str, Any]], Dict[str, int]]:
    """Apply pre-frozen exclusion rules and join PRIMARY_FREE + BONUS_ASSIGNED trials."""
    free_by_pid: Dict[str, Dict[str, Any]] = {}
    assigned_by_pid: Dict[str, Dict[str, Any]] = {}
    for tr in trials:
        pid = str(tr["participant_id"])
        ttype = tr.get("trial_type", "PRIMARY_FREE")
        if ttype == "PRIMARY_FREE" and pid not in free_by_pid:
            free_by_pid[pid] = tr
        elif ttype == "BONUS_ASSIGNED" and pid not in assigned_by_pid:
            assigned_by_pid[pid] = tr

    counts = {"total_raw": len(participants), "INCOMPLETE": 0, "DUPLICATE": 0, "COMP_FAIL": 0, "IRI_FAIL": 0, "SPEEDER": 0, "KEPT": 0}
    seen_pids = set()
    kept_free: List[Dict[str, Any]] = []
    kept_assigned: List[Dict[str, Any]] = []

    durations = [float(p["duration_sec"]) for p in participants if float(p.get("duration_sec", -99)) > 0]
    speed_floor = 45.0
    if len(durations) >= 10:
        med = float(np.median(durations))
        sd = float(np.std(durations, ddof=1))
        speed_floor = max(45.0, med - 2.0 * sd)

    for p in participants:
        pid = str(p["participant_id"])
        if pid in seen_pids:
            counts["DUPLICATE"] += 1
            continue
        seen_pids.add(pid)

        tr = free_by_pid.get(pid)
        if (
            tr is None
            or float(tr.get("regret_t0p", -99)) < 0
            or float(tr.get("regret_t1", -99)) < 0
            or float(tr.get("resp_t0p", -99)) < 0
            or float(tr.get("resp_t1", -99)) < 0
        ):
            counts["INCOMPLETE"] += 1
            continue
        if int(p.get("comp_check_attempts", 99)) > 2 or not parse_bool(p.get("comp_check_passed", False)):
            counts["COMP_FAIL"] += 1
            continue
        if not parse_bool(p.get("iri_attention_passed", False)):
            counts["IRI_FAIL"] += 1
            continue
        if float(p.get("duration_sec", 0)) < speed_floor:
            counts["SPEEDER"] += 1
            continue

        merged = dict(p)
        merged.update(tr)
        merged["regret_t0p"] = float(tr["regret_t0p"])
        merged["regret_t1"] = float(tr["regret_t1"])
        merged["delta_r"] = merged["regret_t1"] - merged["regret_t0p"]
        merged["resp_t0p"] = float(tr["resp_t0p"])
        merged["resp_t1"] = float(tr["resp_t1"])
        merged["delta_resp"] = merged["resp_t1"] - merged["resp_t0p"]
        merged["draw_chosen_t0p"] = float(tr["draw_chosen_t0p"])
        merged["draw_foregone_t0p"] = float(tr["draw_foregone_t0p"])
        kept_free.append(merged)

        tr_a = assigned_by_pid.get(pid)
        if (
            tr_a is not None
            and float(tr_a.get("regret_t0p", -99)) >= 0
            and float(tr_a.get("regret_t1", -99)) >= 0
            and float(tr_a.get("resp_t0p", -99)) >= 0
            and float(tr_a.get("resp_t1", -99)) >= 0
        ):
            ma = dict(p)
            ma.update(tr_a)
            ma["regret_t0p"] = float(tr_a["regret_t0p"])
            ma["regret_t1"] = float(tr_a["regret_t1"])
            ma["delta_r"] = ma["regret_t1"] - ma["regret_t0p"]
            ma["resp_t0p"] = float(tr_a["resp_t0p"])
            ma["resp_t1"] = float(tr_a["resp_t1"])
            ma["delta_resp"] = ma["resp_t1"] - ma["resp_t0p"]
            ma["sigma_chosen"] = float(tr_a["sigma_chosen"])
            ma["draw_chosen_t0p"] = float(tr_a["draw_chosen_t0p"])
            kept_assigned.append(ma)

        counts["KEPT"] += 1

    return kept_free, kept_assigned, counts


def run_analysis(participants: List[Dict[str, Any]], trials: List[Dict[str, Any]], is_demo: bool = False) -> Dict[str, Any]:
    kept_free, kept_assigned, excl = apply_exclusions(participants, trials)

    choice_summary = {}
    for cell in sorted(VALID_CELLS):
        sub = [r for r in kept_free if r["condition_cell"] == cell]
        n = len(sub)
        n_sw = sum(1 for r in sub if r["choice_action"] == "SWITCH")
        p_sw = n_sw / n if n > 0 else float("nan")
        binom_p = float(stats.binomtest(n_sw, n, 0.5).pvalue) if n > 0 else float("nan")
        choice_summary[cell] = {"n": n, "n_switch": n_sw, "p_switch": p_sw, "binom_p_vs_0.5": binom_p}

    # P1..P4 Primary Causal Confirmatory Family (m=4, UNCHANGED)
    eq_rows = [r for r in kept_free if r["uncertainty_arm"] == "EQUAL"]
    eq_n = len(eq_rows)
    eq_n_sw = sum(1 for r in eq_rows if r["choice_action"] == "SWITCH")
    p1_choice_eq = {
        "n": eq_n,
        "n_switch": eq_n_sw,
        "p_switch": eq_n_sw / eq_n if eq_n > 0 else float("nan"),
        "p": float(stats.binomtest(eq_n_sw, eq_n, 0.5).pvalue) if eq_n > 0 else float("nan"),
    }
    p2_choice_rev = {
        **choice_summary["REV_ASYM"],
        "p": choice_summary["REV_ASYM"]["binom_p_vs_0.5"],
    }

    by_cell_delta = {c: np.array([r["delta_r"] for r in kept_free if r["condition_cell"] == c], dtype=float) for c in VALID_CELLS}
    by_cell_t0p = {c: np.array([r["regret_t0p"] for r in kept_free if r["condition_cell"] == c], dtype=float) for c in VALID_CELLS}
    by_cell_t1 = {c: np.array([r["regret_t1"] for r in kept_free if r["condition_cell"] == c], dtype=float) for c in VALID_CELLS}
    anova_delta = anova_2x2_between(by_cell_delta)
    anova_t0p = anova_2x2_between(by_cell_t0p)
    anova_t1 = anova_2x2_between(by_cell_t1)
    p3_mapping_x_unc = anova_delta["interaction_Mapping_x_Uncertainty_ITT"]

    asg_low = np.array([r["delta_r"] for r in kept_assigned if abs(r["sigma_chosen"] - 0.40) < 0.05], dtype=float)
    asg_high = np.array([r["delta_r"] for r in kept_assigned if abs(r["sigma_chosen"] - 1.20) < 0.05], dtype=float)
    p4_assigned_unc = welch_t_and_d(asg_low, asg_high)

    raw_ps_primary = {
        "P1_choice_EQ_binom": p1_choice_eq["p"],
        "P2_choice_REV_ASYM_binom": p2_choice_rev["p"],
        "P3_mapping_x_unc_ITT_deltaR": p3_mapping_x_unc["p"],
        "P4_assigned_unc_Low_vs_High_deltaR": p4_assigned_unc["p"],
    }
    adj_ps = holm_bonferroni({k: (1.0 if math.isnan(v) else v) for k, v in raw_ps_primary.items()})

    # S1..S4 Secondary
    eq_sw_t0p = np.array([r["regret_t0p"] for r in eq_rows if r["choice_action"] == "SWITCH"], dtype=float)
    eq_st_t0p = np.array([r["regret_t0p"] for r in eq_rows if r["choice_action"] == "STAY"], dtype=float)
    s1_noncausal_eq_regret = welch_t_and_d(eq_sw_t0p, eq_st_t0p)
    s2_tost_eq = tost_two_sample(eq_sw_t0p, eq_st_t0p, sesoi_d=0.20, alpha=0.05)

    ra_rows = [r for r in kept_free if r["condition_cell"] == "REV_ASYM"]
    ra_sw_dr = np.array([r["delta_r"] for r in ra_rows if r["choice_action"] == "SWITCH"], dtype=float)
    ra_st_dr = np.array([r["delta_r"] for r in ra_rows if r["choice_action"] == "STAY"], dtype=float)
    s3_noncausal_rev_delta = welch_t_and_d(ra_sw_dr, ra_st_dr)

    loss_secondary = {}
    for cell in sorted(VALID_CELLS):
        sub_all = [r for r in kept_free if r["condition_cell"] == cell]
        sub_loss = [r for r in sub_all if r["draw_chosen_t0p"] < 0.0]
        loss_secondary[cell] = {
            "n_all": len(sub_all),
            "n_loss_Xc_lt_0": len(sub_loss),
            "retain_pct": round(100.0 * len(sub_loss) / len(sub_all), 1) if sub_all else 0.0,
            "mean_t0p_all": float(np.mean([r["regret_t0p"] for r in sub_all])) if sub_all else float("nan"),
            "mean_t0p_loss": float(np.mean([r["regret_t0p"] for r in sub_loss])) if sub_loss else float("nan"),
            "mean_deltaR_all": float(np.mean([r["delta_r"] for r in sub_all])) if sub_all else float("nan"),
            "mean_deltaR_loss": float(np.mean([r["delta_r"] for r in sub_loss])) if sub_loss else float("nan"),
        }

    # S5 (H5): Secondary Responsibility-Regret Double Dissociation
    all_sw_resp0 = np.array([r["resp_t0p"] for r in kept_free if r["choice_action"] == "SWITCH"], dtype=float)
    all_st_resp0 = np.array([r["resp_t0p"] for r in kept_free if r["choice_action"] == "STAY"], dtype=float)
    all_sw_resp1 = np.array([r["resp_t1"] for r in kept_free if r["choice_action"] == "SWITCH"], dtype=float)
    all_st_resp1 = np.array([r["resp_t1"] for r in kept_free if r["choice_action"] == "STAY"], dtype=float)
    ra_sw_resp1 = np.array([r["resp_t1"] for r in ra_rows if r["choice_action"] == "SWITCH"], dtype=float)
    ra_st_resp1 = np.array([r["resp_t1"] for r in ra_rows if r["choice_action"] == "STAY"], dtype=float)
    by_cell_dresp = {c: np.array([r["delta_resp"] for r in kept_free if r["condition_cell"] == c], dtype=float) for c in VALID_CELLS}
    anova_dresp = anova_2x2_between(by_cell_dresp)
    asg_low_dresp = np.array([r["delta_resp"] for r in kept_assigned if abs(r["sigma_chosen"] - 0.40) < 0.05], dtype=float)
    asg_high_dresp = np.array([r["delta_resp"] for r in kept_assigned if abs(r["sigma_chosen"] - 1.20) < 0.05], dtype=float)
    h5_resp_block = {
        "note": "H5 ikincil çift-ayrışma bloğu (P1..P4 ailesini büyütmez). H5a SWITCH/STAY farkları seçime koşulludur ve NEDENSEL DEĞİLDİR. 2x2 ΔResp TOST ±0.20 SD düzeyinde güçsüzdür; 'tersinme yok' kanıtı olarak sunulamaz.",
        "H5a_noncausal_resp_t0p_SWITCH_vs_STAY_all": welch_t_and_d(all_sw_resp0, all_st_resp0),
        "H5a_noncausal_resp_t1_SWITCH_vs_STAY_all": welch_t_and_d(all_sw_resp1, all_st_resp1),
        "H5a_noncausal_resp_t1_SWITCH_vs_STAY_REV_ASYM": welch_t_and_d(ra_sw_resp1, ra_st_resp1),
        "H5b_causal_ITT_delta_resp_2x2_anova": anova_dresp,
        "H5c_causal_BONUS_ASSIGNED_delta_resp_welch": welch_t_and_d(asg_low_dresp, asg_high_dresp),
        "H5c_causal_BONUS_ASSIGNED_delta_resp_TOST_d020": tost_two_sample(asg_low_dresp, asg_high_dresp, sesoi_d=0.20, alpha=0.05),
    }

    # S6: Secondary Tobit Model Comparison (Boltzmann vs. top-1 vs. top-2 on BONUS_ASSIGNED)
    s6_block: Dict[str, Any] = {
        "note": "İkincil S6 Tobit model karşılaştırması (Boltzmann vs top-1 vs top-2, ortak sigma ve [0,100] sansürleme). top-1 = lim_{beta->inf} Boltzmann olduğundan cezasız held-out log-loss top-1 ile yüksek-beta Boltzmann'ı tek başına ayıramaz; BIC + sınır kontrolü birlikte yorumlanır. Yaşam boyu beta'nın doğrudan ölçümü değil, dışsal model kısıtıdır."
    }
    asg_with_draws = [r for r in kept_assigned if r.get("foregone_draws_t1")]
    if len(asg_with_draws) >= 25:
        Y_list = [json.loads(r["foregone_draws_t1"]) if isinstance(r["foregone_draws_t1"], str) else r["foregone_draws_t1"] for r in asg_with_draws]
        x_arr = np.array([r["draw_chosen_t0p"] for r in asg_with_draws], dtype=float)
        Y_arr = np.array(Y_list, dtype=float)
        r1_arr = np.array([r["regret_t1"] for r in asg_with_draws], dtype=float)
        s6_block.update(compare_s6_models(x_arr, Y_arr, r1_arr))
    else:
        s6_block["status"] = "yetersiz_bonus_assigned_gozlemi_min_25"

    return {
        "meta": {
            "data_status": "SYNTHETIC_DEMO_ONLY_NOT_HUMAN_DATA" if is_demo else "EMPIRICAL_INPUT",
            "exclusions": excl,
        },
        "choice_t0_unconditional": choice_summary,
        "primary_unconditional_anova": {
            "regret_t0p": anova_t0p,
            "regret_t1": anova_t1,
            "delta_r_t1_minus_t0p": anova_delta,
        },
        "primary_causal_confirmatory_family_holm_m4": {
            "P1_choice_EQ_binom": {**p1_choice_eq, "p_holm": adj_ps["P1_choice_EQ_binom"]},
            "P2_choice_REV_ASYM_binom": {**p2_choice_rev, "p_holm": adj_ps["P2_choice_REV_ASYM_binom"]},
            "P3_mapping_x_unc_ITT_deltaR": {**p3_mapping_x_unc, "p_holm": adj_ps["P3_mapping_x_unc_ITT_deltaR"]},
            "P4_assigned_unc_Low_vs_High_deltaR": {**p4_assigned_unc, "p_holm": adj_ps["P4_assigned_unc_Low_vs_High_deltaR"]},
        },
        "secondary_noncausal_or_underpowered": {
            "S1_noncausal_K1_insufficiency_EQ_regret_t0p": {
                "note": "Serbest SWITCH/STAY secimine kosulludur; secici katilimci ozellikleri dislanamadigindan nedensel saf failiyet testi degildir.",
                **s1_noncausal_eq_regret,
            },
            "S2_TOST_SESOI_0.20_UNDERPOWERED": {
                "note": "d=0.20 TOST n=244'te gucsuzdur; birincil olcut degildir.",
                **s2_tost_eq,
            },
            "S3_noncausal_REV_ASYM_SWITCH_vs_STAY_deltaR": {
                "note": "Kendi-secimli (endogenous) gruplar oldugundan nedensel degildir.",
                **s3_noncausal_rev_delta,
            },
            "S4_descriptive_loss_conditional_COLLIDER_BIAS": {
                "note": "Sonuc degiskenine (X_c < 0) kosullanmis betimsel tablo; birincil hipotez testi olarak kullanilamaz.",
                "cells": loss_secondary,
            },
            "S5_H5_resp_dissociation": h5_resp_block,
            "S6_secondary_tobit_boltzmann_vs_topk_BONUS_ASSIGNED": s6_block,
        },
    }


def generate_synthetic_demo(n_per_cell: int = 244, seed: int = 20261224) -> Tuple[List[Dict[str, Any]], List[Dict[str, Any]]]:
    """Generate schema-compliant SYNTHETIC demo data (PRIMARY_FREE + BONUS_ASSIGNED + resp_t0p/resp_t1)."""
    rng = np.random.default_rng(seed)
    participants: List[Dict[str, Any]] = []
    trials: List[Dict[str, Any]] = []
    cell_cfg = [
        ("STD_EQ", "STANDARD", "EQUAL", 0.80, 0.80, 0.41),
        ("REV_EQ", "REVERSED", "EQUAL", 0.80, 0.80, 0.41),
        ("STD_ASYM", "STANDARD", "ASYMMETRIC", 0.40, 1.20, 0.28),
        ("REV_ASYM", "REVERSED", "ASYMMETRIC", 1.20, 0.40, 0.62),
    ]
    pid_idx = 1
    for cell, ag, unc, s_def, s_alt, p_sw in cell_cfg:
        for _ in range(n_per_cell):
            pid = f"DEMO_{pid_idx:04d}"
            pid_idx += 1
            is_sw = bool(rng.random() < p_sw)
            s_c, s_f = (s_alt, s_def) if is_sw else (s_def, s_alt)
            x_c = float(np.clip(rng.normal(0.0, s_c), -4.0, 4.0))
            y_1 = float(np.clip(rng.normal(0.0, s_f), -4.0, 4.0))
            y_12 = np.clip(rng.normal(0.0, s_f, size=12), -4.0, 4.0)
            m = y_12.max()
            w = np.exp(1.5 * (y_12 - m))
            cf_boltz = float((w * y_12).sum() / w.sum())

            u0 = x_c if x_c >= 0 else 2.25 * x_c
            ag_pen = 4.0 if is_sw else 0.0
            r0 = float(np.clip(18.0 * max(0.0, y_1 - u0) + ag_pen + rng.normal(0.0, 12.0), 0.0, 100.0))
            r1 = float(np.clip(18.0 * max(0.0, cf_boltz - 0.55 * u0) + 0.5 * ag_pen + rng.normal(0.0, 12.0), 0.0, 100.0))

            resp_base = (68.0 if is_sw else 44.0) + rng.normal(0.0, 14.0)
            resp0 = float(np.clip(resp_base, 0.0, 100.0))
            resp1 = float(np.clip(resp_base + rng.normal(0.0, 8.0), 0.0, 100.0))

            participants.append({
                "participant_id": pid,
                "study_wave": "SYNTHETIC_DEMO",
                "condition_cell": cell,
                "agency_arm": ag,
                "uncertainty_arm": unc,
                "exposure_n_arm": 12,
                "comp_check_attempts": 1,
                "comp_check_passed": True,
                "iri_attention_passed": True,
                "duration_sec": float(rng.uniform(360, 780)),
                "mc_agency_resp": int(rng.integers(4, 8) if is_sw else rng.integers(2, 6)),
                "mc_unpred_default": int(rng.integers(5, 8) if s_def > 1.0 else rng.integers(1, 4)),
                "mc_unpred_alt": int(rng.integers(5, 8) if s_alt > 1.0 else rng.integers(1, 4)),
                "mc_default_recommend": int(rng.integers(1, 5)),
            })
            trials.append({
                "participant_id": pid,
                "trial_type": "PRIMARY_FREE",
                "sigma_default": s_def,
                "sigma_alt": s_alt,
                "choice_action": "SWITCH" if is_sw else "STAY",
                "sigma_chosen": s_c,
                "sigma_foregone": s_f,
                "draw_chosen_t0p": round(x_c, 4),
                "draw_foregone_t0p": round(y_1, 4),
                "regret_t0p": round(r0, 1),
                "regret_t1": round(r1, 1),
                "resp_t0p": round(resp0, 1),
                "resp_t1": round(resp1, 1),
                "foregone_draws_t1": json.dumps([round(float(v), 4) for v in y_12]),
            })

            asg_low_flag = bool(rng.random() < 0.5)
            sa_c, sa_f = (0.40, 1.20) if asg_low_flag else (1.20, 0.40)
            xa = float(np.clip(rng.normal(0.0, sa_c), -4.0, 4.0))
            ya1 = float(np.clip(rng.normal(0.0, sa_f), -4.0, 4.0))
            ya12 = np.clip(rng.normal(0.0, sa_f, size=12), -4.0, 4.0)
            ma = ya12.max()
            wa = np.exp(1.0 * (ya12 - ma))
            cfa = float((wa * ya12).sum() / wa.sum())
            ua0 = xa if xa >= 0 else 2.25 * xa
            ra0 = float(np.clip(18.0 * max(0.0, ya1 - ua0) + rng.normal(0.0, 12.0), 0.0, 100.0))
            ra1 = float(np.clip(18.0 * max(0.0, cfa - 0.55 * ua0) + rng.normal(0.0, 12.0), 0.0, 100.0))
            resp_a_base = 15.0 + rng.normal(0.0, 10.0)
            respa0 = float(np.clip(resp_a_base, 0.0, 100.0))
            respa1 = float(np.clip(resp_a_base + rng.normal(0.0, 6.0), 0.0, 100.0))
            trials.append({
                "participant_id": pid,
                "trial_type": "BONUS_ASSIGNED",
                "sigma_default": sa_c,
                "sigma_alt": sa_f,
                "choice_action": "ASSIGNED",
                "sigma_chosen": sa_c,
                "sigma_foregone": sa_f,
                "draw_chosen_t0p": round(xa, 4),
                "draw_foregone_t0p": round(ya1, 4),
                "regret_t0p": round(ra0, 1),
                "regret_t1": round(ra1, 1),
                "resp_t0p": round(respa0, 1),
                "resp_t1": round(respa1, 1),
                "foregone_draws_t1": json.dumps([round(float(v), 4) for v in ya12]),
            })
    return participants, trials


def safe_two_sided_t_power(df: float, ncp: float, alpha: float) -> float:
    tc = float(stats.t.ppf(1.0 - alpha / 2.0, df))
    if df <= 120:
        p_hi = float(stats.nct.sf(tc, df, ncp))
        p_lo = float(stats.nct.cdf(-tc, df, ncp))
        if math.isfinite(p_hi) and math.isfinite(p_lo):
            return p_hi + p_lo
    fc = tc ** 2
    val = float(stats.ncf.sf(fc, 1.0, df, ncp ** 2))
    if math.isfinite(val):
        return val
    z_crit = float(stats.norm.ppf(1.0 - alpha / 2.0))
    return float(stats.norm.sf(z_crit - abs(ncp)) + stats.norm.cdf(-z_crit - abs(ncp)))


def mc_power_welch_unequal(n_total: int, p_switch: float, d: float, alpha: float, reps: int, rng: np.random.Generator) -> float:
    n1 = rng.binomial(n_total, p_switch, size=reps)
    n2 = n_total - n1
    valid = (n1 >= 3) & (n2 >= 3)
    if not np.any(valid):
        return 0.0
    n1v = n1[valid].astype(float)
    n2v = n2[valid].astype(float)
    m1 = rng.normal(d, 1.0 / np.sqrt(n1v))
    m2 = rng.normal(0.0, 1.0 / np.sqrt(n2v))
    v1 = rng.chisquare(n1v - 1.0) / (n1v - 1.0)
    v2 = rng.chisquare(n2v - 1.0) / (n2v - 1.0)
    se2 = v1 / n1v + v2 / n2v
    t_stat = (m1 - m2) / np.sqrt(se2)
    df = (se2 ** 2) / ((v1 / n1v) ** 2 / (n1v - 1.0) + (v2 / n2v) ** 2 / (n2v - 1.0))
    t_crit = stats.t.ppf(1.0 - alpha / 2.0, df)
    return float(np.sum(np.abs(t_stat) > t_crit) / reps)


def mc_power_tost_two_sample(n1: int, n2: int, sesoi_d: float, alpha: float, reps: int, rng: np.random.Generator) -> float:
    m1 = rng.normal(0.0, 1.0 / math.sqrt(n1), size=reps)
    m2 = rng.normal(0.0, 1.0 / math.sqrt(n2), size=reps)
    v1 = rng.chisquare(n1 - 1, size=reps) / (n1 - 1)
    v2 = rng.chisquare(n2 - 1, size=reps) / (n2 - 1)
    sp = np.sqrt(((n1 - 1) * v1 + (n2 - 1) * v2) / (n1 + n2 - 2))
    se = np.sqrt(v1 / n1 + v2 / n2)
    df = (se ** 2) ** 2 / ((v1 / n1) ** 2 / (n1 - 1) + (v2 / n2) ** 2 / (n2 - 1))
    bound = sesoi_d * sp
    diff = m1 - m2
    t_lo = (diff + bound) / se
    t_hi = (diff - bound) / se
    t_crit = stats.t.ppf(1.0 - alpha, df)
    return float(np.mean((t_lo > t_crit) & (t_hi < -t_crit)))


def exact_power_binom(n: int, p_alt: float, alpha: float) -> float:
    ks = np.arange(0, n + 1)
    pmf_alt = stats.binom.pmf(ks, n, p_alt)
    pvals = np.array([stats.binomtest(int(k), n, 0.5).pvalue for k in ks])
    return float(np.sum(pmf_alt[pvals < alpha]))


def mc_power_anova_2x2(n_cell: int, f: float, alpha: float, reps: int, rng: np.random.Generator) -> float:
    df2 = 4 * (n_cell - 1)
    c_est = rng.normal(4.0 * f, math.sqrt(4.0 / n_cell), size=reps)
    ms_err = rng.chisquare(df2, size=reps) / df2
    f_stat = (c_est ** 2) / ((4.0 / n_cell) * ms_err)
    f_crit = stats.f.ppf(1.0 - alpha, 1, df2)
    return float(np.mean(f_stat > f_crit))


def find_min_n_cell(power_fn, target: float = 0.90, lo: int = 20, hi: int = 2000) -> int:
    if power_fn(hi) < target:
        return -1
    while lo < hi:
        mid = (lo + hi) // 2
        if power_fn(mid) >= target:
            hi = mid
        else:
            lo = mid + 1
    return lo


def run_test_based_mc_power(reps: int = 4000, seed: int = 20261224) -> None:
    rng = np.random.default_rng(seed)
    print(f"=== NEDENSEL BİRİNCİL AİLE (m=4, alpha_min=0.0125) + H5 TOST GÜÇ ANALİZİ (reps={reps}) ===\n")

    print("--- P1 (Birincil, Koşulsuz): Havuzlanmış Eşit Hücreler P(SWITCH) != 0.50 (N_EQ = 2*n_cell) ---")
    for p_alt in [0.42, 0.41, 0.40]:
        p244 = exact_power_binom(488, p_alt, 0.0125)
        n90 = next((nc for nc in range(40, 600, 2) if exact_power_binom(2 * nc, p_alt, 0.0125) >= 0.90), -1)
        print(f"  p={p_alt:.2f} | alpha=0.0125 | Güç @ n_cell=244 (N_EQ=488): {p244:.3f} | %90 için n_cell={n90:3d} (N_4h={4*n90}, +%20={math.ceil(4*n90/0.8)})")

    print("\n--- P2 (Birincil, Koşulsuz — DARBOĞAZ): REV_ASYM P(SWITCH) != 0.50 (n = n_cell) ---")
    for p_alt in [0.60, 0.62, 0.65]:
        p244 = exact_power_binom(244, p_alt, 0.0125)
        n90 = next((nc for nc in range(40, 600, 2) if exact_power_binom(nc, p_alt, 0.0125) >= 0.90), -1)
        print(f"  p={p_alt:.2f} | alpha=0.0125 | Güç @ n_cell=244: {p244:.3f} | %90 için n_cell={n90:3d} (N_4h={4*n90}, +%20={math.ceil(4*n90/0.8)})")

    print("\n--- P3 (Birincil, Koşulsuz ITT): 2x2 Eşleme x Belirsizlik ANOVA (4*n_cell) ---")
    for f in [0.15, 0.17, 0.20]:
        p244 = mc_power_anova_2x2(244, f, 0.0125, reps, rng)
        def _p3(nc: int) -> float:
            df2 = 4 * (nc - 1)
            fc = stats.f.ppf(1.0 - 0.0125, 1, df2)
            return float(stats.ncf.sf(fc, 1, df2, 4 * nc * (f ** 2)))
        n90 = find_min_n_cell(_p3, 0.90, 20, 1000)
        print(f"  f={f:.2f} | alpha=0.0125 | MC Güç @ n_cell=244: {p244:.3f} | %90 için n_cell={n90:3d} (N_4h={4*n90}, +%20={math.ceil(4*n90/0.8)})")

    print("\n--- P4 (Birincil, Koşulsuz): BONUS_ASSIGNED Rastgele Low-sigma vs High-sigma (N=4*n_cell, 50/50) ---")
    for d in [0.20, 0.25, 0.30]:
        p244 = mc_power_welch_unequal(976, 0.50, d, 0.0125, reps, rng)
        def _p4(nc: int) -> float:
            return safe_two_sided_t_power(4 * nc - 2, d * math.sqrt(nc), 0.0125)
        n90 = find_min_n_cell(_p4, 0.90, 20, 1000)
        print(f"  d={d:.2f} | alpha=0.0125 | MC Güç @ n_cell=244 (N=976): {p244:.3f} | %90 için n_cell={n90:3d} (N_4h={4*n90}, +%20={math.ceil(4*n90/0.8)})")

    print("\n--- S5 (H5 İkincil): ΔResp TOST Güç Denetimi (alpha=0.05, n_cell=244, N=976, gerçek fark=0) ---")
    for label, n1, n2 in [
        ("BONUS_ASSIGNED (488 vs 488, koşulsuz)", 488, 488),
        ("EQ SWITCH vs STAY (244 vs 244, NEDENSEL DEĞİL)", 244, 244),
        ("REV_ASYM SWITCH vs STAY (122 vs 122, NEDENSEL DEĞİL)", 122, 122),
    ]:
        p020 = mc_power_tost_two_sample(n1, n2, 0.20, 0.05, reps, rng)
        p025 = mc_power_tost_two_sample(n1, n2, 0.25, 0.05, reps, rng)
        p030 = mc_power_tost_two_sample(n1, n2, 0.30, 0.05, reps, rng)
        print(f"  {label}: SESOI d=0.20 -> {p020:.3f} | d=0.25 -> {p025:.3f} | d=0.30 -> {p030:.3f}")


def run_model_recovery_benchmark(n_obs: int = 976, reps: int = 40, seed: int = 20261224) -> None:
    """Generative model recovery: Boltzmann(0.30/1.00/1.50), top-1, top-2 on identical 80/20 splits."""
    rng = np.random.default_rng(seed)
    n_tr = int(0.8 * n_obs)
    true_specs = [
        ("boltzmann_0.30", "boltzmann", 0.30),
        ("boltzmann_1.00", "boltzmann", 1.00),
        ("boltzmann_1.50", "boltzmann", 1.50),
        ("top1", "top1", None),
        ("top2", "top2", None),
    ]
    print(f"=== S6 ÜRETİCİ MODEL GERİ-KAZANIMI: BOLTZMANN vs. TOP-1 vs. TOP-2 (BONUS_ASSIGNED, N={n_obs}, 80/20, reps={reps}) ===")
    for noise_sd in (12.0, 18.0):
        print(f"\n--- VAS Gürültü SD = {noise_sd:.1f} (Tobit [0,100] olabilirlik, ortak sigma >= 1.0) ---")
        for label, tfamily, tbeta in true_specs:
            bic_wins = {c: 0 for c in S6_CANDIDATES}
            ho_wins = {c: 0 for c in S6_CANDIDATES}
            ho_losses = {c: [] for c in S6_CANDIDATES}
            b_hats = []
            for _ in range(reps):
                is_low = rng.random(n_obs) < 0.5
                s_c = np.where(is_low, 0.40, 1.20)
                s_f = np.where(is_low, 1.20, 0.40)
                x_c = np.clip(rng.normal(0.0, s_c), -4.0, 4.0)
                Y = np.clip(rng.normal(0.0, s_f[:, None], size=(n_obs, 12)), -4.0, 4.0)
                if tfamily == "boltzmann":
                    cf_true = cf_boltzmann_matrix(Y, tbeta)
                elif tfamily == "top1":
                    cf_true = cf_topk_matrix(Y, 1)
                else:
                    cf_true = cf_topk_matrix(Y, 2)
                u0 = np.where(x_c >= 0.0, x_c, 2.25 * x_c)
                r1 = np.clip(18.0 * np.maximum(0.0, cf_true - 0.55 * u0) + rng.normal(0.0, noise_sd, size=n_obs), 0.0, 100.0)

                fits = {c: fit_s6_candidate(c, x_c[:n_tr], Y[:n_tr], r1[:n_tr]) for c in S6_CANDIDATES}
                bic_wins[min(S6_CANDIDATES, key=lambda c: fits[c]["bic"])] += 1
                te_nll = {c: eval_s6_heldout_logloss(fits[c], x_c[n_tr:], Y[n_tr:], r1[n_tr:]) for c in S6_CANDIDATES}
                ho_wins[min(S6_CANDIDATES, key=lambda c: te_nll[c])] += 1
                for c in S6_CANDIDATES:
                    ho_losses[c].append(te_nll[c])
                b_hats.append(fits["boltzmann"]["beta"])

            arr = np.array(b_hats)
            print(
                f"  TRUE={label:14s} | BIC%: B={100*bic_wins['boltzmann']/reps:5.1f} T1={100*bic_wins['top1']/reps:5.1f} T2={100*bic_wins['top2']/reps:5.1f} "
                f"| HO-NLL%: B={100*ho_wins['boltzmann']/reps:5.1f} T1={100*ho_wins['top1']/reps:5.1f} T2={100*ho_wins['top2']/reps:5.1f} "
                f"| mean HO-NLL: B={np.mean(ho_losses['boltzmann']):.4f} T1={np.mean(ho_losses['top1']):.4f} T2={np.mean(ho_losses['top2']):.4f} "
                f"| beta_hat med={np.median(arr):.2f} [{np.percentile(arr,5):.2f},{np.percentile(arr,95):.2f}]"
            )


def load_csv(path: Path, required_cols: set) -> List[Dict[str, Any]]:
    with path.open("r", encoding="utf-8", newline="") as f:
        reader = csv.DictReader(f)
        if reader.fieldnames is None:
            raise ValueError(f"Boş CSV dosyası: {path}")
        missing = required_cols - set(reader.fieldnames)
        if missing:
            raise ValueError(f"{path} dosyasında eksik sütunlar: {sorted(missing)}")
        return list(reader)


def main() -> int:
    ap = argparse.ArgumentParser(description="Pişmanlık tersinmesi 2x2 deney analiz ve güç betiği (v1.4)")
    ap.add_argument("--demo", action="store_true", help="Sentetik demo verisiyle boru hattını test et")
    ap.add_argument("--n-per-cell", type=int, default=244, help="Demo için hücre başına gözlem sayısı")
    ap.add_argument("--seed", type=int, default=20261224, help="RNG tohumu")
    ap.add_argument("--mc-reps", type=int, default=4000, help="Monte Carlo güç tekrar sayısı")
    ap.add_argument("--participants", type=Path, help="participants.csv dosya yolu")
    ap.add_argument("--trials", type=Path, help="trials.csv dosya yolu")
    ap.add_argument("--out-json", type=Path, help="Sonuç JSON çıkış yolu")
    ap.add_argument("--power-only", action="store_true", help="Nedensel birincil aile ve H5 TOST güç analizini bas")
    ap.add_argument("--model-recovery", "--beta-recovery", dest="model_recovery", action="store_true", help="S6 Boltzmann vs top-1/top-2 üretici model geri-kazanımını koş")
    args = ap.parse_args()

    if args.power_only:
        run_test_based_mc_power(reps=args.mc_reps, seed=args.seed)
        return 0

    if args.model_recovery:
        run_model_recovery_benchmark(n_obs=4 * args.n_per_cell, reps=40, seed=args.seed)
        return 0

    if args.demo:
        participants, trials = generate_synthetic_demo(args.n_per_cell, args.seed)
        res = run_analysis(participants, trials, is_demo=True)
    elif args.participants and args.trials:
        participants = load_csv(args.participants, REQUIRED_PARTICIPANT_COLS)
        trials = load_csv(args.trials, REQUIRED_TRIAL_COLS)
        res = run_analysis(participants, trials, is_demo=False)
    else:
        ap.error("--demo, --power-only, --model-recovery veya (--participants ve --trials) belirtmelisiniz.")
        return 2

    out_str = json.dumps(res, indent=2, ensure_ascii=False)
    if args.out_json:
        args.out_json.write_text(out_str, encoding="utf-8")
        print(f"Sonuç yazıldı: {args.out_json}")
    else:
        print(out_str)
    return 0


if __name__ == "__main__":
    sys.exit(main())
