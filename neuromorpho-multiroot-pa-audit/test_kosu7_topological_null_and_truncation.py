#!/usr/bin/env python3
"""Pure Python 3 stdlib unit & brute-force combinatorial tests for Kosu 7.

Compatible with `python3 -B -O -W error -m unittest` (zero third-party imports, zero bare `assert`).
"""
from __future__ import annotations

import importlib.util
import random
import unittest
from pathlib import Path
from typing import Dict, List, Tuple

_HERE = Path(__file__).resolve().parent
_KOSU7_PATH = _HERE / "kosu7_topological_null_and_truncation.py"


def _load_kosu7():
    spec = importlib.util.spec_from_file_location("u203_kosu7_mod", str(_KOSU7_PATH))
    if spec is None or spec.loader is None:
        raise ImportError(f"Cannot load {_KOSU7_PATH}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _num_leaves(tree) -> int:
    if tree is None:
        return 1
    return _num_leaves(tree[0]) + _num_leaves(tree[1])


def _num_segments(tree) -> int:
    return 2 * _num_leaves(tree) - 1


def _sum_pa_and_cherries(tree) -> Tuple[float, int]:
    if tree is None:
        return 0.0, 0
    r = _num_leaves(tree[0])
    l = _num_leaves(tree[1])
    if r + l == 2:
        ap = 0.0
        ch = 1
    else:
        ap = abs(r - l) / float(r + l - 2)
        ap = float(ap)
        ch = 0
    sl, cl = _sum_pa_and_cherries(tree[0])
    sr, cr = _sum_pa_and_cherries(tree[1])
    return ap + sl + sr, ch + cl + cr


def _expand_terminal_ways(tree) -> List[Tuple[object, float]]:
    m = _num_leaves(tree)

    def _rec(node):
        if node is None:
            return [(None, None)]
        res = []
        for nl in _rec(node[0]):
            res.append((nl, node[1]))
        for nr in _rec(node[1]):
            res.append((node[0], nr))
        return res

    w = 1.0 / float(m)
    return [(c, w) for c in _rec(tree)]


def _expand_segmental_ways(tree) -> List[Tuple[object, float]]:
    s_tot = _num_segments(tree)
    w = 1.0 / float(s_tot)

    def _rec(node):
        ways = [(node, None)]
        if node is not None:
            for nl in _rec(node[0]):
                ways.append((nl, node[1]))
            for nr in _rec(node[1]):
                ways.append((node[0], nr))
        return ways

    return [(t, w) for t in _rec(tree)]


def _exact_brute_force_forest(B: int, R: int, mode: str) -> Tuple[float, float]:
    init_forest = tuple(None for _ in range(R))
    dist: Dict[Tuple[object, ...], float] = {init_forest: 1.0}

    for _ in range(B):
        nxt: Dict[Tuple[object, ...], float] = {}
        for forest, p_f in dist.items():
            if mode == "yule":
                weights = [_num_leaves(t) for t in forest]
            elif mode == "segmental":
                weights = [_num_segments(t) for t in forest]
            else:
                raise ValueError(mode)
            tot_w = float(sum(weights))
            for k in range(R):
                p_pick_root = weights[k] / tot_w
                sub_ways = (
                    _expand_terminal_ways(forest[k])
                    if mode == "yule"
                    else _expand_segmental_ways(forest[k])
                )
                for new_tree, p_sub in sub_ways:
                    nf = forest[:k] + (new_tree,) + forest[k + 1 :]
                    nxt[nf] = nxt.get(nf, 0.0) + p_f * p_pick_root * p_sub
        dist = nxt

    exp_pa = 0.0
    exp_fc = 0.0
    for forest, prob in dist.items():
        s_tot = 0.0
        c_tot = 0
        for t in forest:
            st, ct = _sum_pa_and_cherries(t)
            s_tot += st
            c_tot += ct
        exp_pa += prob * (s_tot / float(B))
        exp_fc += prob * (c_tot / float(B))
    return exp_pa, exp_fc


class TestKosu7TopologicalNullsAndAudit(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.k7 = _load_kosu7()
        cls.nulls = cls.k7.ExactMultiRootTreeNulls(max_tips=120)

    def test_01_mckenzie_steel_yule_cherries_theorem(self) -> None:
        self.assertAlmostEqual(self.nulls.c_yule[2], 1.0, places=13)
        for m in range(3, 80):
            self.assertAlmostEqual(self.nulls.c_yule[m], m / 3.0, places=12)

    def test_02_exact_yule_forest_vs_bruteforce_markov(self) -> None:
        for R in (1, 2, 3, 4):
            for B in (1, 2, 3, 4, 5):
                if R == 4 and B == 5:
                    continue
                bf_pa, bf_fc = _exact_brute_force_forest(B, R, mode="yule")
                cf_pa = self.nulls.expected_pa_yule_forest(B, R)
                cf_fc = self.nulls.expected_fcherry_yule_forest(B, R)
                self.assertAlmostEqual(cf_pa, bf_pa, places=12, msg=f"Yule PA mismatch at B={B}, R={R}")
                self.assertAlmostEqual(cf_fc, bf_fc, places=12, msg=f"Yule f_cherry mismatch at B={B}, R={R}")

    def test_03_exact_segmental_q05_forest_vs_bruteforce_markov(self) -> None:
        for R in (1, 2, 3, 4):
            for B in (1, 2, 3, 4, 5):
                if R == 4 and B == 5:
                    continue
                bf_pa, bf_fc = _exact_brute_force_forest(B, R, mode="segmental")
                cf_pa = self.nulls.expected_pa_segmental_forest(B, R)
                cf_fc = self.nulls.expected_fcherry_segmental_forest(B, R)
                self.assertAlmostEqual(cf_pa, bf_pa, places=12, msg=f"Segmental PA mismatch at B={B}, R={R}")
                self.assertAlmostEqual(cf_fc, bf_fc, places=12, msg=f"Segmental f_cherry mismatch at B={B}, R={R}")

    def test_04_multiroot_monotone_polya_and_balanced_sawtooth(self) -> None:
        for r_prev in range(1, 8):
            r_next = r_prev + 1
            self.assertGreater(
                self.nulls.expected_pa_yule_forest(15, r_prev),
                self.nulls.expected_pa_yule_forest(15, r_next),
            )
            self.assertGreater(
                self.nulls.expected_pa_segmental_forest(15, r_prev),
                self.nulls.expected_pa_segmental_forest(15, r_next),
            )
            self.assertLess(
                self.nulls.expected_fcherry_yule_forest(15, r_prev),
                self.nulls.expected_fcherry_yule_forest(15, r_next),
            )
            self.assertLess(
                self.nulls.expected_fcherry_segmental_forest(15, r_prev),
                self.nulls.expected_fcherry_segmental_forest(15, r_next),
            )
        # Sparse multi-root regime (1 <= B/R < 2, e.g. B=9, R=6): balanced-stem forces b_k=1 cherries -> sharp drop
        self.assertAlmostEqual(self.nulls.expected_pa_balanced_yule_forest(9, 6), 3.0 / 9.0, places=12)
        self.assertGreater(
            self.nulls.expected_pa_yule_forest(9, 1) - self.nulls.expected_pa_balanced_yule_forest(9, 6),
            0.10,
        )
        # Exact b=2 sawtooth peak (B=12, R=6 -> six 3-tip stems, each PA = 1/2 = 0.5)
        self.assertAlmostEqual(self.nulls.expected_pa_balanced_yule_forest(12, 6), 0.5, places=12)

    def test_05_exact_shapley_kitagawa_identity(self) -> None:
        rng = random.Random(20270101)
        pa_vp_ap = [rng.uniform(0.2, 1.0) for _ in range(250)]
        pa_vp_ba = [rng.uniform(0.2, 1.0) for _ in range(250)]
        fc_ap = [rng.uniform(0.05, 0.70) for _ in range(250)]
        fc_ba = [rng.uniform(0.10, 0.85) for _ in range(250)]
        rec, sh_int, sh_che = self.k7.exact_shapley_cherry_decomposition(pa_vp_ap, pa_vp_ba, fc_ap, fc_ba)
        for i in range(250):
            direct = (1.0 - fc_ap[i]) * pa_vp_ap[i] - (1.0 - fc_ba[i]) * pa_vp_ba[i]
            self.assertLess(abs(rec[i] - direct), 1e-15)
            self.assertLess(abs(direct - (sh_int[i] + sh_che[i])), 1e-15)

    def test_06_frozen_v110_csv_hashes_untouched_and_e2e_audit(self) -> None:
        expected_shas = {
            "allen668_spiny_exact.csv": "0ed6d038f82481ab1eee49cab38ab1486125ac6a3630b7d4d2551752030eb55c",
            "run6_neuromorpho_dis_cells.csv": "0f38cd5e19273fd55095076bc613f57b0b98a8bc4b6748cf5f575e99b5f903f1",
        }
        self.assertEqual(self.k7.sha256_file(self.k7.DEFAULT_ALLEN_CSV), expected_shas["allen668_spiny_exact.csv"])
        self.assertEqual(self.k7.sha256_file(self.k7.DEFAULT_RUN6_CSV), expected_shas["run6_neuromorpho_dis_cells.csv"])

        res = self.k7.run_full_kosu7_audit(b_webb=199)
        h_arch = res["run6_topological_null_and_shapley_audit"]["run6_human_confirmatory_archive"]
        h_dver = res["run6_topological_null_and_shapley_audit"]["run6_human_donor_verified"]
        m_arch = res["run6_topological_null_and_shapley_audit"]["run6_mouse_confirmatory_archive"]
        self.assertGreater(h_arch["excess_yule_q0"]["p_perm"], 0.025)
        self.assertGreater(h_arch["excess_segmental_q05"]["p_perm"], 0.025)
        self.assertLess(h_dver["excess_yule_q0"]["p_perm"], 0.025)
        self.assertLess(m_arch["excess_yule_q0"]["p_perm"], 0.025)

        for sec in (h_arch, h_dver, m_arch):
            self.assertLess(sec["shapley_van_pelt_decomposition"]["max_algebraic_identity_error"], 1e-14)

        tr_u = res["allen668_formal_truncation_audit"]["human_unseen_28"]["pooled_two_group_intact_minus_trunc"]
        self.assertGreater(tr_u["cr2_p"], 0.10)
        self.assertGreater(tr_u["wls_p"], 0.05)
        tr_all_fe = res["allen668_formal_truncation_audit"]["human_all_668_106"]["within_donor_discordant"]["dpa"]
        self.assertEqual(tr_all_fe["n_discordant_donors"], 11)
        self.assertLess(tr_all_fe["donor_paired_diff_intact_minus_trunc"], 0.0)
        self.assertLess(tr_all_fe["p_exact_signflip"], 0.025)

        loao = res["human_loao_9_of_9_jackknife"]
        self.assertEqual(loao["raw_dpa_pass_perm_alpha025_count"], 3)
        self.assertEqual(loao["raw_dpa_pass_cr2_alpha025_count"], 1)
        lewis_row = [r for r in loao["rows"] if r["dropped_archive"] == "Lewis"][0]
        self.assertLess(lewis_row["raw_dpa"]["p_cr2_bm"], 0.025)


if __name__ == "__main__":
    unittest.main()
