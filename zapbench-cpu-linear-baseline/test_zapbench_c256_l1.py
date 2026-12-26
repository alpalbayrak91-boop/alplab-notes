#!/usr/bin/env python3
"""Unit tests for standalone CPU-only ZAPBench C256_global_L1_exact baseline."""

from __future__ import annotations

import unittest
import numpy as np

from run_zapbench_c256_l1 import (
    CONDITIONS_HOLDOUT,
    CONDITIONS_TRAIN,
    PREDICTION_WINDOW_LENGTH,
    TOTAL_TIMESTEPS,
    accumulate_gram_exact,
    adjust_condition_bounds_for_split,
    build_train_window_index,
    get_condition_bounds,
    get_num_windows,
    huber_loss_and_grad,
    solve_ridge,
)


class TestZapbenchC256L1(unittest.TestCase):
    def test_exact_gram_matches_direct_design_matrix(self) -> None:
        rng = np.random.default_rng(7)
        traces = rng.normal(size=(TOTAL_TIMESTEPS, 12)).astype(np.float32)
        context = 8
        h = PREDICTION_WINDOW_LENGTH
        conds = (0, 8)

        xtx_fast, xty_fast, n_fast = accumulate_gram_exact(traces, conds, "train", context)

        xs, ys = [], []
        for c in conds:
            lo, hi = adjust_condition_bounds_for_split("train", *get_condition_bounds(c), context)
            n_win = get_num_windows(lo, hi, context)
            z = traces[lo:hi, :].astype(np.float64)
            for w in range(n_win):
                xw = z[w : w + context, :].T
                yw = z[w + context : w + context + h, :].T
                xs.append(np.hstack([xw, np.ones((z.shape[1], 1))]))
                ys.append(yw)
        x_mat = np.vstack(xs)
        y_mat = np.vstack(ys)

        self.assertEqual(n_fast, x_mat.shape[0])
        self.assertLess(np.max(np.abs(xtx_fast - x_mat.T @ x_mat)), 1e-8)
        self.assertLess(np.max(np.abs(xty_fast - x_mat.T @ y_mat)), 1e-8)

    def test_l1_and_huber_grad_match_finite_difference(self) -> None:
        rng = np.random.default_rng(13)
        # Keep entries bounded away from zero for exact L1 subgradient differentiability check
        err = rng.choice([-1.0, 1.0], size=(64, 16)).astype(np.float32) * rng.uniform(0.05, 0.5, size=(64, 16)).astype(np.float32)
        eps = 1e-4

        for delta in (0.0, 0.005):
            _, g = huber_loss_and_grad(err, delta)
            for r, c in ((0, 0), (17, 5), (63, 15)):
                e_plus = err.copy()
                e_minus = err.copy()
                e_plus[r, c] += eps
                e_minus[r, c] -= eps
                l_plus, _ = huber_loss_and_grad(e_plus, delta)
                l_minus, _ = huber_loss_and_grad(e_minus, delta)
                fd = (l_plus - l_minus) / (2.0 * eps)
                self.assertAlmostEqual(float(g[r, c]), fd, delta=1e-4)

    def test_zero_leakage_across_train_val_test_and_holdout(self) -> None:
        context = 256
        h = PREDICTION_WINDOW_LENGTH
        specs = build_train_window_index(CONDITIONS_TRAIN, context)
        spec_conds = {s[0] for s in specs}

        # Holdout taxis (cond 3) must never appear in training windows
        for hc in CONDITIONS_HOLDOUT:
            self.assertNotIn(hc, spec_conds)

        # Every train target timestep must stay strictly below val/test targets
        for cond, lo, hi, n_win in specs:
            max_target_end = lo + (n_win - 1) + context + h
            self.assertLessEqual(max_target_end, hi)
            val_lo, _ = adjust_condition_bounds_for_split("val", *get_condition_bounds(cond), context)
            val_first_target = val_lo + context
            self.assertLessEqual(max_target_end, val_first_target)

    def test_l1_finetune_improves_mae_under_heavy_tailed_noise(self) -> None:
        rng = np.random.default_rng(123)
        n, c, h = 400, 4, 2
        x = rng.normal(size=(n, c)).astype(np.float32)
        w_true = np.array([[0.6, -0.3], [0.2, 0.5], [-0.4, 0.1], [0.1, 0.2]], dtype=np.float32)
        b_true = np.array([0.05, -0.05], dtype=np.float32)
        # Asymmetric heavy-tailed outliers shift L2 away from L1 optimum
        noise = rng.laplace(scale=0.05, size=(n, h)).astype(np.float32)
        noise[:20] += 3.0
        y = x @ w_true + b_true[None, :] + noise

        x_aug = np.hstack([x, np.ones((n, 1), dtype=np.float32)]).astype(np.float64)
        w_ridge = solve_ridge(x_aug.T @ x_aug, x_aug.T @ y.astype(np.float64), alpha=1.0)
        w_lin = w_ridge[:c, :].astype(np.float32)
        w_bias = w_ridge[c, :].astype(np.float32)
        mae_before = float(np.abs(x @ w_lin + w_bias[None, :] - y).mean())

        m_w = np.zeros_like(w_lin)
        v_w = np.zeros_like(w_lin)
        m_b = np.zeros_like(w_bias)
        v_b = np.zeros_like(w_bias)
        for step in range(1, 201):
            err = x @ w_lin + w_bias[None, :] - y
            _, d_err = huber_loss_and_grad(err, 0.0)
            g_w = x.T @ d_err
            g_b = d_err.sum(axis=0)
            m_w = 0.9 * m_w + 0.1 * g_w
            v_w = 0.999 * v_w + 0.001 * (g_w * g_w)
            m_b = 0.9 * m_b + 0.1 * g_b
            v_b = 0.999 * v_b + 0.001 * (g_b * g_b)
            w_lin -= 0.01 * (m_w / (1 - 0.9**step)) / (np.sqrt(v_w / (1 - 0.999**step)) + 1e-8)
            w_bias -= 0.01 * (m_b / (1 - 0.9**step)) / (np.sqrt(v_b / (1 - 0.999**step)) + 1e-8)

        mae_after = float(np.abs(x @ w_lin + w_bias[None, :] - y).mean())
        self.assertLess(mae_after, mae_before)


if __name__ == "__main__":
    unittest.main()
