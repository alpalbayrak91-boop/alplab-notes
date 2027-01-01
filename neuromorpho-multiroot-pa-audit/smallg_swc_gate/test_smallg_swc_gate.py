"""Unit tests for smallg_swc_gate (pure stdlib; zero bare assert statements; python3 -O -W error safe)."""

from __future__ import annotations

import json
import math
import random
import tempfile
import unittest
from pathlib import Path

import cli
from smallg_cluster import (
    cluster_balance_diagnostics,
    cr2_bell_mccaffrey_ols,
    exact_sign_flip_permutation,
    run_smallg_audit,
    student_t_crit,
    student_t_two_sided_p,
    wild_cluster_bootstrap_t,
    wls_cluster_equal,
)
from swc_gate import audit_swc_text, verify_donor_age_match


SWC_FIXTURES = {
    "C1_asymmetric_4tip": (
        "1 1 0.0 0.0 0.0 1.0 -1\n"
        "2 3 10.0 0.0 0.0 1.0 1\n"
        "3 3 10.0 10.0 0.0 1.0 2\n"
        "4 3 20.0 0.0 0.0 1.0 2\n"
        "5 3 20.0 10.0 0.0 1.0 4\n"
        "6 3 30.0 0.0 0.0 1.0 4\n"
        "7 3 30.0 10.0 0.0 1.0 6\n"
        "8 3 40.0 0.0 0.0 1.0 6\n"
    ),
    "C2_terminal_2tip": (
        "1 1 0.0 0.0 0.0 1.0 -1\n"
        "2 3 10.0 0.0 0.0 1.0 1\n"
        "3 3 10.0 10.0 0.0 1.0 2\n"
        "4 3 20.0 0.0 0.0 1.0 2\n"
    ),
    "C3_multifurc_3way": (
        "1 1 0.0 0.0 0.0 1.0 -1\n"
        "2 3 10.0 0.0 0.0 1.0 1\n"
        "3 3 20.0 0.0 0.0 1.0 2\n"
        "4 3 20.0 10.0 0.0 1.0 3\n"
        "5 3 30.0 0.0 0.0 1.0 3\n"
        "6 3 10.0 10.0 0.0 1.0 2\n"
        "7 3 10.0 -10.0 0.0 1.0 2\n"
    ),
    "C4_curved_soma_root": (
        "1 1 0.0 0.0 0.0 2.0 -1\n"
        "2 3 3.0 4.0 0.0 1.0 1\n"
        "3 3 6.0 0.0 0.0 1.0 2\n"
        "4 3 16.0 0.0 0.0 1.0 3\n"
        "5 3 6.0 10.0 0.0 1.0 3\n"
    ),
    "C5_disconnected_2root": (
        "1 1 0.0 0.0 0.0 1.0 -1\n"
        "2 3 10.0 0.0 0.0 1.0 1\n"
        "3 3 10.0 10.0 0.0 1.0 2\n"
        "4 3 20.0 0.0 0.0 1.0 2\n"
        "5 1 100.0 0.0 0.0 1.0 -1\n"
        "6 3 110.0 0.0 0.0 1.0 5\n"
    ),
    "C6_pure_cycle": (
        "1 3 0.0 0.0 0.0 1.0 3\n"
        "2 3 10.0 0.0 0.0 1.0 1\n"
        "3 3 5.0 10.0 0.0 1.0 2\n"
    ),
    "C7_orphan_parent": (
        "1 1 0.0 0.0 0.0 1.0 -1\n"
        "2 3 10.0 0.0 0.0 1.0 99\n"
        "3 3 0.0 10.0 0.0 1.0 1\n"
    ),
    "C8_zero_length_branch": (
        "1 1 0.0 0.0 0.0 1.0 -1\n"
        "2 3 10.0 0.0 0.0 1.0 1\n"
        "3 3 10.0 0.0 0.0 1.0 2\n"
        "4 3 20.0 0.0 0.0 1.0 2\n"
    ),
    "C9_axon_on_basal_isolation": (
        # Basal dendrite (type=3) has a single (1,1) terminal bifurcation at node 2 -> PA=0.0.
        # An axon (type=2) branches off basal node 3 and splits into 3 axon tips.
        # Without compartment-induced subgraph isolation, node 3's axon children would leak
        # into basal {3} tip counts and distort basal PA from 0.0 to 0.5!
        "1 1 0.0 0.0 0.0 2.0 -1\n"
        "2 3 10.0 0.0 0.0 1.0 1\n"
        "3 3 20.0 0.0 0.0 1.0 2\n"
        "4 3 10.0 10.0 0.0 1.0 2\n"
        "5 2 25.0 0.0 0.0 0.5 3\n"
        "6 2 30.0 5.0 0.0 0.5 5\n"
        "7 2 30.0 -5.0 0.0 0.5 5\n"
        "8 2 35.0 5.0 0.0 0.5 6\n"
        "9 2 35.0 10.0 0.0 0.5 6\n"
    ),
    "C10_pyramidal_soma_4_roots": (
        # Normal pyramidal soma (type=1) with 4 primary neurite roots (3 basal + 1 apical)
        # and zero neurite multifurcations -> n_multifurc=0, n_soma_multifurc=1, status=PASS.
        "1 1 0.0 0.0 0.0 5.0 -1\n"
        "2 3 10.0 0.0 0.0 1.0 1\n"
        "3 3 20.0 5.0 0.0 1.0 2\n"
        "4 3 20.0 -5.0 0.0 1.0 2\n"
        "5 3 -10.0 0.0 0.0 1.0 1\n"
        "6 3 0.0 -10.0 0.0 1.0 1\n"
        "7 4 0.0 10.0 0.0 1.5 1\n"
        "8 4 5.0 20.0 0.0 1.0 7\n"
        "9 4 -5.0 20.0 0.0 1.0 7\n"
    ),
}


def _closed_form_df_bm_intercept(sizes):
    """Exact Bell-McCaffrey df_BM for intercept-only OLS under Phi = I_N."""
    n = float(sum(sizes))
    ps = [s / n for s in sizes]
    G = len(ps)
    tr_p = 0.0
    frob_sq = 0.0
    for g in range(G):
        for h in range(G):
            num = (ps[g] if g == h else 0.0) - ps[g] * ps[h]
            val = num / math.sqrt((1.0 - ps[g]) * (1.0 - ps[h]))
            if g == h:
                tr_p += val
            frob_sq += val * val
    return (tr_p * tr_p) / frob_sq


class TestSmallGClusterInference(unittest.TestCase):
    def _make_design(self, sizes):
        rng = random.Random(12345)
        clusters = []
        y = []
        for g, n_g in enumerate(sizes):
            clusters.extend([f"G{g}"] * n_g)
            for _ in range(n_g):
                y.append(rng.gauss(0.1, 0.3))
        return y, clusters

    def test_01_student_t_exact_reference_values(self):
        self.assertAlmostEqual(student_t_crit(0.05, 1.0), 12.7062047364, places=7)
        self.assertAlmostEqual(student_t_crit(0.05, 8.0), 2.306004135, places=7)
        self.assertAlmostEqual(student_t_two_sided_p(2.306004135, 8.0), 0.05, places=7)

    def test_02_cluster_balance_diagnostics_exact(self):
        sizes = [142, 44, 10, 8, 6, 5, 4, 3, 3]
        _, clusters = self._make_design(sizes)
        diag = cluster_balance_diagnostics(clusters)
        self.assertEqual(diag["G"], 9)
        self.assertEqual(diag["N"], 225)
        self.assertAlmostEqual(diag["max_cluster_share"], 142.0 / 225.0, places=10)
        self.assertAlmostEqual(diag["hhi"], 0.44165925925925925, places=10)
        self.assertAlmostEqual(diag["kish_neff"], 1.0 / 0.44165925925925925, places=8)

    def test_03_wls_cr1_equals_onesample_t(self):
        sizes = [142, 44, 10, 8, 6, 5, 4, 3, 3]
        y, clusters = self._make_design(sizes)
        res = wls_cluster_equal(y, clusters)
        cm = res["cluster_means"]
        mean_cm = sum(cm) / len(cm)
        se_cm = math.sqrt(sum((v - mean_cm) ** 2 for v in cm) / ((len(cm) - 1) * len(cm)))
        t_ref = mean_cm / se_cm
        p_ref = student_t_two_sided_p(t_ref, 8.0)
        self.assertAlmostEqual(res["estimate"], mean_cm, places=12)
        self.assertAlmostEqual(res["t_stat"], t_ref, places=12)
        self.assertAlmostEqual(res["p_value"], p_ref, places=12)
        self.assertEqual(res["df"], 8)

    def test_04_cr2_bell_mccaffrey_df_exact_g9_and_g7(self):
        s9 = [142, 44, 10, 8, 6, 5, 4, 3, 3]
        y9, c9 = self._make_design(s9)
        r9 = cr2_bell_mccaffrey_ols(y9, c9)
        self.assertAlmostEqual(r9["df_bm"], _closed_form_df_bm_intercept(s9), places=12)
        self.assertAlmostEqual(r9["df_bm"], 1.7977, places=4)
        self.assertTrue(r9["df_bm_lt_4_warning"])

        s7 = [44, 10, 8, 6, 5, 4, 3]
        y7, c7 = self._make_design(s7)
        r7 = cr2_bell_mccaffrey_ols(y7, c7)
        self.assertAlmostEqual(r7["df_bm"], _closed_form_df_bm_intercept(s7), places=12)
        self.assertAlmostEqual(r7["df_bm"], 2.4928, places=4)
        self.assertTrue(r7["df_bm_lt_4_warning"])

    def test_05_cr2_singular_cluster_dummy_guarded(self):
        sizes = [142, 44, 10, 8, 6, 5, 4, 3, 3]
        y, clusters = self._make_design(sizes)
        X = [[1.0, 1.0 if c == "G0" else 0.0] for c in clusters]
        res = cr2_bell_mccaffrey_ols(y, clusters, X=X, contrast_index=1)
        self.assertGreaterEqual(res["singular_cluster_count"], 1)
        self.assertTrue(math.isfinite(res["se_cr2"]))
        self.assertTrue(math.isfinite(res["df_bm"]))

    def test_06_exact_rademacher_wcb_equals_exact_sign_flip(self):
        cm = [0.055, 0.140, 0.280, 0.180, 0.120, 0.090, 0.160, 0.210, -0.040]
        perm = exact_sign_flip_permutation(cm)
        wcb_rad = wild_cluster_bootstrap_t(cm, weights="rademacher")
        self.assertAlmostEqual(perm["p_value"], wcb_rad["p_value"], places=12)
        self.assertEqual(perm["mode"], "exact")
        self.assertEqual(wcb_rad["mode"], "exact_rademacher")

    def test_07_small_g_power_floor_guard(self):
        perm2 = exact_sign_flip_permutation([0.20, 0.30])
        self.assertTrue(perm2["power_insufficient_g_le_4"])
        self.assertAlmostEqual(perm2["min_achievable_p"], 0.5, places=12)
        self.assertFalse(perm2["can_reject_alpha_05"])

        perm7 = exact_sign_flip_permutation([0.1, 0.2, 0.15, 0.05, 0.12, 0.18, -0.01])
        self.assertFalse(perm7["power_insufficient_g_le_4"])
        self.assertAlmostEqual(perm7["min_achievable_p"], 1.0 / 64.0, places=12)
        self.assertTrue(perm7["can_reject_alpha_025"])

    def test_08_webb_wcb_ci_contains_estimate(self):
        cm = [0.055, 0.140, 0.280, 0.180, 0.120, 0.090, 0.160, 0.210, -0.040]
        res = wild_cluster_bootstrap_t(cm, weights="webb", B=499, seed=42)
        est = res["estimate"]
        ci95 = res["cis"]["95.0%"]
        ci975 = res["cis"]["97.5%"]
        self.assertIsNotNone(ci95)
        self.assertIsNotNone(ci975)
        self.assertLess(ci95[0], est)
        self.assertGreater(ci95[1], est)
        self.assertLessEqual(ci975[0], ci95[0] + 1e-6)
        self.assertGreaterEqual(ci975[1], ci95[1] - 1e-6)

    def test_09_full_audit_separates_estimands_and_covariate(self):
        sizes = [142, 44, 10, 8, 6, 5, 4, 3, 3]
        y, clusters = self._make_design(sizes)
        n = len(y)
        x = [-1.0 + 2.0 * i / float(n - 1) for i in range(n)]
        audit = run_smallg_audit(y, clusters, x_covariate=x, covariate_name="d_logL", B_webb=299)
        self.assertIn("primary_cluster_equal", audit)
        self.assertIn("secondary_cell_weighted", audit)
        self.assertIsNotNone(audit["covariate_adjusted"])
        self.assertGreaterEqual(len(audit["warnings"]), 2)


class TestSwcTopologyGate(unittest.TestCase):
    def test_10_c1_asymmetric_4tip(self):
        r = audit_swc_text(SWC_FIXTURES["C1_asymmetric_4tip"])
        self.assertAlmostEqual(r["PA_include_terminal"], 2.0 / 3.0, places=6)
        self.assertAlmostEqual(r["PA_strict_gt2"], 1.0, places=6)
        self.assertAlmostEqual(r["PA_binary_only"], 2.0 / 3.0, places=6)
        self.assertAlmostEqual(r["contraction_excl_soma_root"], 1.0, places=6)
        self.assertAlmostEqual(r["contraction_incl_soma_root"], 1.0, places=6)
        self.assertEqual(r["n_roots"], 1)
        self.assertEqual(r["n_multifurc"], 0)
        self.assertFalse(r["cycle_detected"])
        self.assertEqual(r["status"], "PASS")

    def test_11_c2_terminal_2tip(self):
        r = audit_swc_text(SWC_FIXTURES["C2_terminal_2tip"])
        self.assertAlmostEqual(r["PA_include_terminal"], 0.0, places=6)
        self.assertIsNone(r["PA_strict_gt2"])
        self.assertAlmostEqual(r["PA_binary_only"], 0.0, places=6)
        self.assertEqual(r["status"], "PASS")

    def test_12_c3_multifurc_3way_excluded_by_default(self):
        r = audit_swc_text(SWC_FIXTURES["C3_multifurc_3way"], exclude_multifurc=True)
        self.assertEqual(r["n_multifurc"], 1)
        self.assertAlmostEqual(r["PA_include_terminal"], 0.0, places=6)
        self.assertIsNone(r["PA_strict_gt2"])
        self.assertEqual(r["status"], "WARN")

    def test_13_c4_curved_soma_root_separation(self):
        r = audit_swc_text(SWC_FIXTURES["C4_curved_soma_root"])
        self.assertAlmostEqual(r["contraction_excl_soma_root"], 1.0, places=6)
        self.assertAlmostEqual(r["contraction_incl_soma_root"], 2.6 / 3.0, places=6)
        self.assertEqual(r["status"], "PASS")

    def test_14_c5_c6_c7_c8_adversarial_fixtures(self):
        r5 = audit_swc_text(SWC_FIXTURES["C5_disconnected_2root"])
        self.assertEqual(r5["n_roots"], 2)
        self.assertEqual(r5["status"], "WARN")

        r6 = audit_swc_text(SWC_FIXTURES["C6_pure_cycle"])
        self.assertTrue(r6["cycle_detected"])
        self.assertEqual(r6["n_roots"], 0)
        self.assertIsNone(r6["PA_include_terminal"])
        self.assertEqual(r6["status"], "FAIL_CYCLE")

        r7 = audit_swc_text(SWC_FIXTURES["C7_orphan_parent"])
        self.assertEqual(r7["orphan_count"], 1)
        self.assertEqual(r7["status"], "FAIL_TOPOLOGY")

        r8 = audit_swc_text(SWC_FIXTURES["C8_zero_length_branch"])
        self.assertEqual(r8["zero_len_edges"], 1)
        self.assertAlmostEqual(r8["contraction_excl_soma_root"], 1.0, places=6)
        self.assertEqual(r8["status"], "WARN")

    def test_15_donor_age_float_verification(self):
        self.assertTrue(verify_donor_age_match("23", 23.0))
        self.assertTrue(verify_donor_age_match("23.0", "23.00"))
        self.assertFalse(verify_donor_age_match("23.5", "23.0"))
        self.assertFalse(verify_donor_age_match("unknown", 23.0))
        self.assertFalse(verify_donor_age_match(None, 23.0))

    def test_16_cli_demo_and_swc_exit_codes(self):
        with tempfile.TemporaryDirectory() as tmpdir:
            out_path = Path(tmpdir) / "demo.json"
            rc_demo = cli.main(["--mode", "demo", "--out", str(out_path)])
            self.assertEqual(rc_demo, 0)
            data = json.loads(out_path.read_text(encoding="utf-8"))
            self.assertEqual(data["stats_audit"]["diagnostics"]["G"], 9)
            self.assertEqual(data["swc_audit_C1"]["status"], "PASS")

            cyc_path = Path(tmpdir) / "cycle.swc"
            cyc_path.write_text(SWC_FIXTURES["C6_pure_cycle"], encoding="utf-8")
            rc_cyc = cli.main(["--mode", "swc", "--swc", str(cyc_path), "--out", str(Path(tmpdir) / "cyc.json")])
            self.assertEqual(rc_cyc, 1)

    def test_17_deep_chain_no_recursion_error(self):
        # 2,000-node deep chain exceeds Python default recursion limit (1000)
        lines = ["1 1 0.0 0.0 0.0 2.0 -1"]
        for i in range(2, 2002):
            lines.append(f"{i} 3 {float(i - 1)} 0.0 0.0 1.0 {i - 1}")
        lines.append("2002 3 2001.0 10.0 0.0 1.0 2001")
        lines.append("2003 3 2002.0 0.0 0.0 1.0 2001")
        r = audit_swc_text("\n".join(lines), compartment_types={3})
        self.assertEqual(r["status"], "PASS")
        self.assertAlmostEqual(r["PA_include_terminal"], 0.0, places=6)
        self.assertAlmostEqual(r["contraction_incl_soma_root"], 1.0, places=6)
        self.assertAlmostEqual(r["contraction_excl_soma_root"], 1.0, places=6)

    def test_18_cross_compartment_axon_on_basal_isolation(self):
        # Basal {3} must NOT inherit axon {2} tips branching off basal node 3
        r_basal = audit_swc_text(SWC_FIXTURES["C9_axon_on_basal_isolation"], compartment_types={3})
        self.assertEqual(r_basal["n_comp_bifs"], 1)
        self.assertAlmostEqual(r_basal["PA_include_terminal"], 0.0, places=6)
        self.assertEqual(r_basal["status"], "PASS")

        # Full neurites {2,3,4} includes both basal and axon bifurcations
        r_full = audit_swc_text(SWC_FIXTURES["C9_axon_on_basal_isolation"], compartment_types={2, 3, 4})
        self.assertEqual(r_full["n_comp_bifs"], 3)
        self.assertGreater(r_full["PA_include_terminal"], 0.0)

    def test_19_soma_multifurcation_not_flagged_as_neurite_multifurc(self):
        r = audit_swc_text(SWC_FIXTURES["C10_pyramidal_soma_4_roots"])
        self.assertEqual(r["n_soma_multifurc"], 1)
        self.assertEqual(r["n_multifurc"], 0)
        self.assertEqual(r["status"], "PASS")


if __name__ == "__main__":
    unittest.main()
