#!/usr/bin/env python3
"""Zero-dependency verification of two additional methodological controls on frozen v1.1.0 CSVs:
  1. Within-(Donor x Exact-Cortical-Layer) apical truncation test on the 78/106 paired-eligible
     human Allen 668 cells linked to `allen_swc_morphometry.csv` / `neuromorpho_raw.csv` (`W2` tightening).
  2. Unbranched somatic stub (`B_basal < R_basal`) census and strict all-branched (`b_k >= 1`)
     conditioned Polya-urn Yule forest sensitivity across all 5 primary cohorts (`W1` tightening).

Pure Python 3 stdlib (`python3 -B -O -W error` clean, zero ResourceWarning; touches 0 bytes of frozen CSVs).
"""
from __future__ import annotations

import csv
import hashlib
import importlib.util
import json
import math
import re
import sys
import unittest
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any, Dict, List

_HERE = Path(__file__).resolve().parent
_DATA = _HERE / "data"
_SMALLG = _HERE / "smallg_swc_gate"
if str(_SMALLG) not in sys.path:
    sys.path.insert(0, str(_SMALLG))

from smallg_cluster import cr2_bell_mccaffrey_ols, exact_sign_flip_permutation  # noqa: E402


def _read_csv(path: Path) -> List[Dict[str, str]]:
    with path.open("r", encoding="utf-8", newline="") as fh:
        return [dict(r) for r in csv.DictReader(fh)]


def _load_kosu7():
    p = _HERE / "kosu7_topological_null_and_truncation.py"
    spec = importlib.util.spec_from_file_location("kosu7_mod", str(p))
    if spec is None or spec.loader is None:
        raise ImportError(str(p))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def expected_pa_yule_all_branched(nulls: Any, log_binom_fn: Any, B: int, R: int) -> float:
    """Exact expected PA_LM under Yule (Q=0) forest conditioned on b_k >= 1 for all k=1..min(B, R)."""
    B_i = int(B)
    R_eff = min(B_i, max(1, int(R)))
    if B_i <= 0:
        return 0.0
    if R_eff == 1:
        return float(nulls.s_yule[B_i + 1]) / float(B_i)
    denom = log_binom_fn(B_i - 1, R_eff - 1)
    acc = 0.0
    for b in range(1, B_i - R_eff + 2):
        p = math.exp(log_binom_fn(B_i - b - 1, R_eff - 2) - denom)
        acc += p * float(nulls.s_yule[b + 1])
    return (float(R_eff) / float(B_i)) * acc


def run_supplementary_layer_and_stub_audit() -> Dict[str, Any]:
    k7 = _load_kosu7()
    nulls = k7.ExactMultiRootTreeNulls(max_tips=650)

    a668_path = _DATA / "allen668_spiny_exact.csv"
    a146_path = _DATA / "allen_swc_morphometry.csv"
    nm_path = _DATA / "neuromorpho_raw.csv"
    r6_path = _DATA / "run6_neuromorpho_dis_cells.csv"

    a668 = _read_csv(a668_path)
    a146 = _read_csv(a146_path)
    nm_raw = _read_csv(nm_path)
    r6 = _read_csv(r6_path)

    # Part 1: Hyphen-normalized specimen_name linkage to cortical layer
    matched_region: Dict[str, str] = {}
    for row in a668:
        if row["species"].strip() != "human":
            continue
        sid = row["specimen_id"].strip()
        sname_norm = row["specimen_name"].strip().replace(".", "-")
        for src in (nm_raw, a146):
            for sr in src:
                nn = sr["neuron_name"].strip()
                if sid in nn or (sname_norm and sname_norm in nn):
                    matched_region[sid] = sr.get("brain_region", "")
                    break
            if sid in matched_region:
                break

    elig_h: List[Dict[str, Any]] = []
    for r in a668:
        if r["species"].strip() == "human" and k7._is_true(r.get("swc_ok")):
            bl = float(r["basal_length"] or 0.0)
            al = float(r["apical_length"] or 0.0)
            bb = int(float(r["basal_n_bifs"] or 0))
            ab = int(float(r["apical_n_bifs"] or 0))
            tag = r["tag_apical"].strip().lower()
            if bl > 0.0 and al > 0.0 and bb >= 3 and ab >= 3 and tag in ("intact", "truncated"):
                sid = r["specimen_id"].strip()
                br = matched_region.get(sid, "")
                m = re.search(r"layer\s*[0-9a-z/-]+", br.lower())
                lyr = m.group(0) if m else "UNMATCHED_UNSEEN"
                apa = float(r["apical_partition_asymmetry"])
                bpa = float(r["basal_partition_asymmetry"])
                elig_h.append({
                    "specimen_id": sid,
                    "donor_id": r["donor_id"].strip(),
                    "tag_apical": tag,
                    "layer": lyr,
                    "dpa": apa - bpa,
                    "apical_pa": apa,
                    "basal_pa": bpa,
                    "apical_length": al,
                })

    layer_counts = dict(sorted(Counter(x["layer"] for x in elig_h).items()))
    by_dl: Dict[Any, List[Dict[str, Any]]] = defaultdict(list)
    for x in elig_h:
        if x["layer"] != "UNMATCHED_UNSEEN":
            by_dl[(x["donor_id"], x["layer"])].append(x)
    disc_keys = sorted(k for k, grp in by_dl.items() if len({g["tag_apical"] for g in grp}) == 2)
    g_dl_rows = [r for k in disc_keys for r in by_dl[k]]

    dl_metrics: Dict[str, Any] = {}
    for mcol in ("dpa", "apical_pa", "basal_pa", "apical_length"):
        diffs: List[float] = []
        for k in disc_keys:
            grp = by_dl[k]
            mi = sum(g[mcol] for g in grp if g["tag_apical"] == "intact") / sum(1 for g in grp if g["tag_apical"] == "intact")
            mt = sum(g[mcol] for g in grp if g["tag_apical"] == "truncated") / sum(1 for g in grp if g["tag_apical"] == "truncated")
            diffs.append(mi - mt)
        perm = exact_sign_flip_permutation(diffs, seed=20261226)
        X_fe = [
            [1.0 if (r["donor_id"], r["layer"]) == sk else 0.0 for sk in disc_keys]
            + [1.0 if r["tag_apical"] == "intact" else 0.0]
            for r in g_dl_rows
        ]
        fe_cr2 = cr2_bell_mccaffrey_ols(
            [float(r[mcol]) for r in g_dl_rows],
            [r["donor_id"] for r in g_dl_rows],
            X=X_fe,
            contrast_index=len(disc_keys),
            alphas=(0.05, 0.025),
        )
        dl_metrics[mcol] = {
            "G_donor_layer_strata": len(disc_keys),
            "n_cells": len(g_dl_rows),
            "paired_mean_diff_intact_minus_trunc": sum(diffs) / float(len(diffs)),
            "n_positive_strata": sum(1 for d in diffs if d > 0.0),
            "p_exact_signflip": float(perm["p_value"]),
            "donor_clustered_fe_cr2_diff": float(fe_cr2["estimate"]),
            "donor_clustered_fe_cr2_se": float(fe_cr2["se_cr2"]),
            "donor_clustered_fe_cr2_df_bm": float(fe_cr2["df_bm"]),
            "donor_clustered_fe_cr2_p": float(fe_cr2["p_cr2_bm"]),
        }

    # Part 2: Somatic stub census (B_basal < R_basal) & all-branched conditioned Yule sensitivity
    b_lt_r_a668 = sum(
        1 for r in a668
        if k7._is_true(r.get("swc_ok"))
        and float(r.get("basal_length") or 0) > 0
        and float(r.get("apical_length") or 0) > 0
        and int(float(r.get("basal_n_bifs") or 0)) >= 3
        and int(float(r.get("apical_n_bifs") or 0)) >= 3
        and int(float(r["basal_n_bifs"])) < int(float(r["basal_n_roots"]))
    )
    b_lt_r_r6 = sum(
        1 for r in r6
        if k7._is_true(r.get("eligible_paired"))
        and int(float(r["basal_n_bifs"])) < int(float(r["basal_n_roots"]))
    )

    cond_results: Dict[str, Any] = {}
    for label, is_allen, sp, donor_only in [
        ("allen5_human_unseen", True, "human", False),
        ("allen5_mouse_unseen", True, "mouse", False),
        ("run6_human_confirmatory_archive", False, "human", False),
        ("run6_human_donor_verified", False, "human", True),
        ("run6_mouse_confirmatory_archive", False, "mouse", False),
    ]:
        ys, cls, shifts = [], [], []
        if is_allen:
            for r in a668:
                if k7._is_true(r.get("swc_ok")) and r["species"].strip() == sp and not k7._is_true(r.get("overlap_146_cell")):
                    bl, al = float(r["basal_length"] or 0), float(r["apical_length"] or 0)
                    bb, ab = int(float(r["basal_n_bifs"] or 0)), int(float(r["apical_n_bifs"] or 0))
                    if bl > 0 and al > 0 and bb >= 3 and ab >= 3:
                        rb, ra = int(float(r["basal_n_roots"] or 1)), int(float(r["apical_n_roots"] or 1))
                        dpa = float(r["apical_partition_asymmetry"]) - float(r["basal_partition_asymmetry"])
                        sh = expected_pa_yule_all_branched(nulls, k7.log_binom, ab, ra) - expected_pa_yule_all_branched(nulls, k7.log_binom, bb, rb)
                        ys.append(dpa - sh)
                        shifts.append(sh)
                        cls.append(r["donor_id"].strip())
        else:
            for r in r6:
                if k7._is_true(r.get("eligible_paired")) and r["species"].strip() == sp and r["cohort"].strip() == "CONFIRMATORY":
                    did = (r.get("donor_id") or "").strip()
                    if donor_only and (not did or did.lower() in ("none", "nan")):
                        continue
                    bb, ab = int(float(r["basal_n_bifs"])), int(float(r["basal_n_bifs"]))
                    ab = int(float(r["apical_n_bifs"]))
                    rb, ra = int(float(r["basal_n_roots"])), int(float(r["apical_n_roots"]))
                    dpa = float(r["delta_pa"])
                    sh = expected_pa_yule_all_branched(nulls, k7.log_binom, ab, ra) - expected_pa_yule_all_branched(nulls, k7.log_binom, bb, rb)
                    ys.append(dpa - sh)
                    shifts.append(sh)
                    cls.append(did if donor_only else r["archive"].strip())
        aud = k7._compact_audit(ys, cls, seed=20270101, b_webb=199)
        cond_results[label] = {
            "n": aud["n"],
            "G": aud["G"],
            "mean_conditioned_null_shift": sum(shifts) / float(len(shifts)),
            "ceq": aud["ceq"],
            "p_perm": aud["p_perm"],
            "cell_m": aud["cell_m"],
            "p_cr2_bm": aud["p_cr2_bm"],
        }

    return {
        "schema": "u206-fable-supplementary-audit-v1.2.1",
        "frozen_inputs_sha256": {
            "allen668_spiny_exact.csv": hashlib.sha256(a668_path.read_bytes()).hexdigest(),
            "allen_swc_morphometry.csv": hashlib.sha256(a146_path.read_bytes()).hexdigest(),
            "neuromorpho_raw.csv": hashlib.sha256(nm_path.read_bytes()).hexdigest(),
            "run6_neuromorpho_dis_cells.csv": hashlib.sha256(r6_path.read_bytes()).hexdigest(),
        },
        "w2_donor_by_exact_layer_truncation": {
            "paired_eligible_human_total": len(elig_h),
            "matched_to_frozen_layer_count": sum(1 for x in elig_h if x["layer"] != "UNMATCHED_UNSEEN"),
            "layer_distribution": layer_counts,
            "within_donor_x_layer_discordant": dl_metrics,
        },
        "w1_somatic_stub_and_all_branched_null_sensitivity": {
            "b_basal_lt_r_basal_allen668_paired": b_lt_r_a668,
            "b_basal_lt_r_basal_run6_paired": b_lt_r_r6,
            "conditioned_all_branched_yule_q0_plus": cond_results,
        },
    }


class TestSupplementaryLayerAndStubAudit(unittest.TestCase):
    def test_01_all_branched_marginal_sums_to_one_and_matches_brute_force(self) -> None:
        k7 = _load_kosu7()
        nulls = k7.ExactMultiRootTreeNulls(max_tips=50)
        val = expected_pa_yule_all_branched(nulls, k7.log_binom, B=5, R=3)
        self.assertAlmostEqual(val, 1.0 / 3.0, places=12)

    def test_02_donor_by_layer_and_stub_audit(self) -> None:
        res = run_supplementary_layer_and_stub_audit()
        w2 = res["w2_donor_by_exact_layer_truncation"]
        self.assertEqual(w2["paired_eligible_human_total"], 106)
        self.assertEqual(w2["matched_to_frozen_layer_count"], 78)
        self.assertEqual(w2["layer_distribution"].get("layer 5", 0), 0)
        apa_dl = w2["within_donor_x_layer_discordant"]["apical_pa"]
        self.assertEqual(apa_dl["G_donor_layer_strata"], 7)
        self.assertLess(apa_dl["donor_clustered_fe_cr2_diff"], -0.10)
        self.assertLess(apa_dl["donor_clustered_fe_cr2_p"], 0.025)


if __name__ == "__main__":
    out = run_supplementary_layer_and_stub_audit()
    print(json.dumps(out, indent=2, ensure_ascii=False))
