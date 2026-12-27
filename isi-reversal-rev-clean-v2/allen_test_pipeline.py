#!/usr/bin/env python3
"""Unit tests for the Allen NWB ISI reversal Discovery-Audit pipeline (4 test cases)."""
import unittest
import numpy as np

from allen_extract_nwb_sweeps import to_mv, to_pa, find_step_window
from allen_analyze_isi_reversal import eval_reversal
from allen_confirmatory_audit_tests import holm_bonferroni


class TestAllenISIPipeline(unittest.TestCase):
    def test_unit_safe_conversions(self):
        v_volts = np.array([-0.070, -0.068, 0.030])
        v_mv = np.array([-70.0, -68.0, 30.0])
        np.testing.assert_allclose(to_mv(v_volts), v_mv)
        np.testing.assert_allclose(to_mv(v_mv), v_mv)

        i_amps = np.array([0.0, 1e-10, 2e-10])
        i_pa = np.array([0.0, 100.0, 200.0])
        np.testing.assert_allclose(to_pa(i_amps), i_pa)
        np.testing.assert_allclose(to_pa(i_pa), i_pa)

    def test_find_step_window_ignores_test_pulse(self):
        rate = 1000.0
        stim = np.zeros(3000)
        stim[10:110] = -100.0
        stim[1000:2000] = 200.0
        t0, t1, dur = find_step_window(stim, rate, 200.0)
        self.assertAlmostEqual(t0, 1.0, places=3)
        self.assertAlmostEqual(t1, 2.0, places=3)
        self.assertAlmostEqual(dur, 1.0, places=3)

    def test_eval_reversal_synthetic_u_vs_monotonic(self):
        mono = [{"amp_pa": 100 + 20 * i, "isi_ss_ms": 100.0 - 15.0 * i} for i in range(5)]
        rev_m, _, _, _ = eval_reversal(mono, "isi_ss_ms", 1.10, 20.0)
        self.assertFalse(rev_m)

        u_curve = [
            {"amp_pa": 100, "isi_ss_ms": 80.0},
            {"amp_pa": 120, "isi_ss_ms": 50.0},
            {"amp_pa": 140, "isi_ss_ms": 40.0},
            {"amp_pa": 160, "isi_ss_ms": 48.0},
        ]
        rev_u, s_min, s_rev, ratio = eval_reversal(u_curve, "isi_ss_ms", 1.10, 20.0)
        self.assertTrue(rev_u)
        self.assertEqual(s_min["amp_pa"], 140)
        self.assertEqual(s_rev["amp_pa"], 160)
        self.assertAlmostEqual(ratio, 1.20, places=4)

    def test_holm_bonferroni(self):
        adj = holm_bonferroni([0.01, 0.04, 0.03, 0.005])
        self.assertAlmostEqual(adj[3], 0.02, places=6)
        self.assertAlmostEqual(adj[0], 0.03, places=6)
        self.assertAlmostEqual(adj[2], 0.06, places=6)
        self.assertAlmostEqual(adj[1], 0.06, places=6)


if __name__ == "__main__":
    unittest.main()
