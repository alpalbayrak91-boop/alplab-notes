#!/usr/bin/env python3
"""Screen grouped splits and test inverse remapping. MIT license.

The empirical reference is conditional on supplied inputs and sampled seeds.
Version attribution requires independent run evidence.
"""
from __future__ import annotations

import argparse
import csv
import json
import pathlib
import sys
from collections import defaultdict
from typing import Any, Dict, Iterator, List, Optional, Sequence, Tuple

import numpy as np
import sklearn
from sklearn.model_selection import StratifiedGroupKFold
from sklearn.utils import check_random_state


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION_FAILED: {msg}")


def remap_groups_for_legacy_sgkf(groups: Sequence[Any], random_state: Any = None) -> np.ndarray:
    """Remap group IDs using the inverse permutation for an unshuffled solver."""
    rng = check_random_state(random_state)
    _, groups_inv = np.unique(np.asarray(groups), return_inverse=True)
    n_groups = int(groups_inv.max()) + 1 if len(groups_inv) > 0 else 0
    perm = np.arange(n_groups)
    rng.shuffle(perm)
    inv_perm = np.empty_like(perm)
    inv_perm[perm] = np.arange(n_groups)
    return inv_perm[groups_inv]


def sgkf_compat_split(
    X: Any,
    y: Sequence[Any],
    groups: Sequence[Any],
    n_splits: int = 5,
    shuffle: bool = True,
    random_state: Any = None,
) -> Iterator[Tuple[np.ndarray, np.ndarray]]:
    """Reproduce corrected shuffling given matching solver and RNG semantics."""
    g_arr = np.asarray(groups)
    n_unique_groups = len(np.unique(g_arr))
    if n_splits > n_unique_groups:
        raise ValueError(
            f"Cannot have number of splits n_splits={n_splits} greater than the number of groups: {n_unique_groups}."
        )
    if not shuffle:
        yield from StratifiedGroupKFold(n_splits=n_splits, shuffle=False).split(X, y, g_arr)
        return
    remapped = remap_groups_for_legacy_sgkf(g_arr, random_state=random_state)
    yield from StratifiedGroupKFold(n_splits=n_splits, shuffle=False).split(X, y, remapped)


def simulate_legacy_172_sgkf_split(
    y: Sequence[Any],
    groups: Sequence[Any],
    n_splits: int = 5,
    random_state: Any = None,
) -> List[Tuple[np.ndarray, np.ndarray]]:
    """Simulate legacy index handling using the installed greedy solver."""
    helper = StratifiedGroupKFold(n_splits=n_splits, shuffle=False)
    rng = check_random_state(random_state)
    y_arr = np.asarray(y)
    g_arr = np.asarray(groups)
    _, y_inv, y_cnt = np.unique(y_arr, return_inverse=True, return_counts=True)
    n_classes = len(y_cnt)
    _, groups_inv, groups_cnt = np.unique(g_arr, return_inverse=True, return_counts=True)
    y_counts_per_group = np.zeros((len(groups_cnt), n_classes))
    for class_idx, group_idx in zip(y_inv, groups_inv):
        y_counts_per_group[group_idx, class_idx] += 1

    # Defect in Legacy mapping tested against scikit-learn 1.7.2: shuffles rows of y_counts_per_group without remapping groups_inv
    rng.shuffle(y_counts_per_group)

    y_counts_per_fold = np.zeros((n_splits, n_classes))
    groups_per_fold: Dict[int, set[int]] = defaultdict(set)
    sorted_groups_idx = np.argsort(-np.std(y_counts_per_group, axis=1), kind="stable")
    for group_idx in sorted_groups_idx:
        group_y_counts = y_counts_per_group[group_idx]
        best_fold = helper._find_best_fold(
            y_counts_per_fold=y_counts_per_fold,
            y_cnt=y_cnt,
            group_y_counts=group_y_counts,
        )
        y_counts_per_fold[best_fold] += group_y_counts
        groups_per_fold[int(best_fold)].add(int(group_idx))

    all_idx = np.arange(len(y_arr), dtype=int)
    splits: List[Tuple[np.ndarray, np.ndarray]] = []
    for k in range(n_splits):
        te_mask = np.isin(groups_inv, list(groups_per_fold[k]))
        te_idx = all_idx[te_mask]
        tr_idx = all_idx[~te_mask]
        splits.append((tr_idx, te_idx))
    return splits


def fold_spread_pp(y: np.ndarray, fold_ids: np.ndarray, n_splits: int) -> float:
    """Maximum class-proportion spread (max_k p_{k,c} - min_k p_{k,c}) in percentage points."""
    classes = np.unique(y)
    if len(classes) == 2:
        target_classes = [classes[1]]
    else:
        target_classes = list(classes)
    max_spread = 0.0
    for c in target_classes:
        rates = []
        for k in range(n_splits):
            mask = fold_ids == k
            if not np.any(mask):
                rates.append(0.0)
            else:
                rates.append(float(np.mean(y[mask] == c) * 100.0))
        max_spread = max(max_spread, float(max(rates) - min(rates)))
    return max_spread


def audit_grouped_split(
    y: Sequence[Any],
    groups: Sequence[Any],
    fold_ids: Sequence[int],
    n_splits: int,
    n_seeds: int = 100,
    n_perms: int = 50,
) -> Dict[str, Any]:
    """Screening diagnostic comparing a candidate grouped split against the
    sampled seeds of corrected StratifiedGroupKFold. A flag prompts further checks.
    No software version can be identified by this diagnostic alone.
    """
    y_arr = np.asarray(y)
    g_arr = np.asarray(groups)
    f_arr = np.asarray(fold_ids, dtype=int)
    if n_seeds < 1 or n_perms < 0:
        raise ValueError("Specify a positive number of seeds and nonnegative permutations")
    if not (y_arr.ndim == g_arr.ndim == f_arr.ndim == 1 and y_arr.size == g_arr.size == f_arr.size):
        raise ValueError("Provide one class, group and test-fold label per observation")
    if not np.array_equal(np.asarray(fold_ids), f_arr) or not np.array_equal(np.unique(f_arr), np.arange(n_splits)):
        raise ValueError("Fold labels must cover exactly the integers 0 to n_splits-1")
    classes = np.unique(y_arr)
    X_dummy = np.zeros((len(y_arr), 1))

    leaked_groups = 0
    zero_class_folds = 0
    fold_sizes: List[int] = []
    for k in range(n_splits):
        te_mask = f_arr == k
        tr_mask = ~te_mask
        fold_sizes.append(int(np.sum(te_mask)))
        if set(g_arr[tr_mask].tolist()) & set(g_arr[te_mask].tolist()):
            leaked_groups += 1
        if any(int(np.sum(y_arr[te_mask] == c)) == 0 for c in classes):
            zero_class_folds += 1

    obs_spread = fold_spread_pp(y_arr, f_arr, n_splits)
    obs_size_range = int(max(fold_sizes) - min(fold_sizes))

    env_spread_max = 0.0
    env_size_range_max = 0
    env_zero_folds_max = 0
    for s in range(n_seeds):
        fid = np.full(len(y_arr), -1, dtype=int)
        for k, (_, te) in enumerate(sgkf_compat_split(X_dummy, y_arr, g_arr, n_splits=n_splits, shuffle=True, random_state=s)):
            fid[te] = k
        env_spread_max = max(env_spread_max, fold_spread_pp(y_arr, fid, n_splits))
        sz = [int(np.sum(fid == k)) for k in range(n_splits)]
        env_size_range_max = max(env_size_range_max, int(max(sz) - min(sz)))
        zf = sum(1 for k in range(n_splits) if any(int(np.sum(y_arr[fid == k] == c)) == 0 for c in classes))
        env_zero_folds_max = max(env_zero_folds_max, zf)

    perm_rng = np.random.RandomState(12345)
    for _ in range(n_perms):
        p = perm_rng.permutation(len(y_arr))
        y_p, g_p = y_arr[p], g_arr[p]
        fid = np.full(len(y_arr), -1, dtype=int)
        for k, (_, te) in enumerate(sgkf_compat_split(X_dummy, y_p, g_p, n_splits=n_splits, shuffle=True, random_state=42)):
            fid[te] = k
        env_spread_max = max(env_spread_max, fold_spread_pp(y_p, fid, n_splits))
        sz = [int(np.sum(fid == k)) for k in range(n_splits)]
        env_size_range_max = max(env_size_range_max, int(max(sz) - min(sz)))

        zf = sum(1 for k in range(n_splits) if any(not np.any(y_p[fid == k] == c) for c in classes))
        env_zero_folds_max = max(env_zero_folds_max, zf)

    exceeds_sample = (
        obs_spread > env_spread_max + 1e-9
        or obs_size_range > env_size_range_max
        or zero_class_folds > env_zero_folds_max
    )
    return {
        "group_leakage_folds": leaked_groups,
        "observed_spread_pp": round(obs_spread, 4),
        "observed_size_range": obs_size_range,
        "observed_zero_class_folds": zero_class_folds,
        "sampled_max_spread_pp": round(env_spread_max, 4),
        "sampled_max_size_range": env_size_range_max,
        "sampled_max_zero_class_folds": env_zero_folds_max,
        "exceeds_sampled_maximum": exceeds_sample,
        "reference_seeds": sorted(set(range(n_seeds)).union({42} if n_perms else set())),
        "reference_row_permutations": n_perms,
        "version_attribution": "undetermined",
    }


def run_verification_suite(pkg_dir: pathlib.Path) -> Dict[str, Any]:
    ver_parts = tuple(int(x) for x in sklearn.__version__.split(".")[:2])
    has_native_180 = ver_parts >= (1, 8)

    # 1. Issue #32478 minimal 18-sample / 8-group reproduction
    X_min = np.ones((18, 2))
    y_min = np.array([0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1])
    g_min = np.array([1, 1, 2, 2, 3, 3, 3, 4, 5, 5, 5, 5, 6, 6, 7, 7, 8, 8])
    bug_min = simulate_legacy_172_sgkf_split(y_min, g_min, n_splits=3, random_state=42)
    bug_rates = [round(float(y_min[te].mean()), 3) for _, te in bug_min]
    _require(bug_rates == [0.667, 0.250, 0.286], f"Unexpected #32478 buggy rates: {bug_rates}")
    fix_min = list(sgkf_compat_split(X_min, y_min, g_min, n_splits=3, shuffle=True, random_state=42))
    fix_rates = [round(float(y_min[te].mean()), 3) for _, te in fix_min]
    _require(fix_rates == [0.333, 0.333, 0.333], f"Unexpected #32478 fixed rates: {fix_rates}")

    # Check the tabulations only. No external training data are included.
    studies_csv = pkg_dir / "audited_studies_summary.csv"
    models_csv = pkg_dir / "retrained_models_summary.csv"
    _require(studies_csv.is_file(), f"Missing {studies_csv}")
    _require(models_csv.is_file(), f"Missing {models_csv}")

    with studies_csv.open(encoding="utf-8") as fp:
        study_rows = list(csv.DictReader(fp))
    _require(len(study_rows) == 11, f"Expected 11 study summary rows, got {len(study_rows)}")
    matched = sum(r["evidence_class"] == "comparison" for r in study_rows)
    limited = sum(r["evidence_class"] == "limited" for r in study_rows)
    n_leaks = sum(int(r["group_leakage"]) for r in study_rows)
    _require(matched == 6 and limited == 3 and n_leaks == 0, "Unexpected tabulation")
    with models_csv.open(encoding="utf-8") as fp:
        model_rows = list(csv.DictReader(fp))
    _require(len(model_rows) == 16, f"Expected 16 retrained model rows, got {len(model_rows)}")

    for r in model_rows:
        diff = (float(r["score_180"])-float(r["score_172"]))*100
        _require(abs(diff-float(r["delta_pp"])) < 0.01001, "Reported delta outside rounding interval")
    group = [r for r in model_rows if r["study_id"] == "respiratory_v1"]
    n_positive = sum(float(row["delta_pp"])>0 for row in group)
    _require(n_positive == len(group) == 8, "Unexpected model-level direction")
    _require(len({r["study_id"] for r in model_rows}) == 4, "Expected four datasets")
    pooled = sorted(float(row["auxiliary_metric_delta_pp"]) for row in group)
    _require(pooled[0] == -0.27 and pooled[-1] == 3.09, "Pooled range changed")

    # A valid corrected split can exceed every maximum observed at seeds 0..99
    # for a particular metric, even with no leakage.
    counts = [[2, 0], [2, 0], [5, 3], [4, 2], [3, 1], [3, 5]]
    groups, labels = np.array([(g, c) for g, row in enumerate(counts)
                               for c, n in enumerate(row) for _ in range(n)]).T
    fid = np.full(len(labels), -1, dtype=int)
    for i, (_, idx) in enumerate(sgkf_compat_split(
            np.zeros((len(labels), 1)), labels, groups, n_splits=3, shuffle=True, random_state=170)):
        fid[idx] = i
    diag = audit_grouped_split(labels, groups, fid, n_splits=3)
    _require(diag["observed_spread_pp"] == 50.0 and diag["sampled_max_spread_pp"] == 41.0714
             and diag["exceeds_sampled_maximum"] and diag["version_attribution"] == "undetermined",
             "Finite-sample diagnostic regression")

    # Verify boundary check when n_splits > n_groups
    raised_gt = False
    try:
        list(sgkf_compat_split(np.zeros((6, 1)), [0, 1, 0, 1, 0, 1], [10, 10, 10, 20, 20, 20], n_splits=3))
    except ValueError:
        raised_gt = True
    _require(raised_gt, "sgkf_compat_split must raise ValueError when n_splits > n_groups")

    summary = {
        "status": "ALL_CHECKS_PASSED",
        "runtime_sklearn_version": sklearn.__version__,
        "native_180_present": has_native_180,
        "issue_32478_buggy_fold_rates": bug_rates,
        "issue_32478_fixed_fold_rates": fix_rates,
        "corrected_split_outside_sample": diag,
        "tabulated_repositories": len(study_rows),
        "group_overlap_count_in_table": n_leaks,
        "dataset_model_comparisons": len(model_rows),
        "positive_deltas_same_split": n_positive,
        "pooled_oof_delta_range_pp": [min(pooled),max(pooled)]
    }
    return summary


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(description="Verify StratifiedGroupKFold screening and legacy backport")
    ap.add_argument(
        "--pkg-dir",
        type=pathlib.Path,
        default=pathlib.Path(__file__).resolve().parent,
        help="Directory containing audited_studies_summary.csv and retrained_models_summary.csv",
    )
    args = ap.parse_args(argv)
    res = run_verification_suite(args.pkg_dir)
    print(json.dumps(res, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
