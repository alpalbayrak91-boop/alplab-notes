"""CLI entrypoint for smallg_swc_gate: Small-G Cluster Inference & SWC Reproducibility Gate."""

from __future__ import annotations

import argparse
import csv
import json
import sys
from pathlib import Path
from typing import List, Optional, Set

from smallg_cluster import run_smallg_audit
from swc_gate import audit_swc_text


DEMO_SWC_C1 = """\
1 1 0.0 0.0 0.0 1.0 -1
2 3 10.0 0.0 0.0 1.0 1
3 3 10.0 10.0 0.0 1.0 2
4 3 20.0 0.0 0.0 1.0 2
5 3 20.0 10.0 0.0 1.0 4
6 3 30.0 0.0 0.0 1.0 4
7 3 30.0 10.0 0.0 1.0 6
8 3 40.0 0.0 0.0 1.0 6
"""


def _parse_compartments(raw: Optional[str]) -> Optional[Set[int]]:
    if raw is None or not raw.strip():
        return None
    return {int(tok.strip()) for tok in raw.split(",") if tok.strip()}


def _run_stats_csv(
    csv_path: str,
    y_col: str,
    cluster_col: str,
    x_col: Optional[str],
    seed: int,
) -> dict:
    y_vals: List[float] = []
    c_vals: List[str] = []
    x_vals: List[float] = []
    with open(csv_path, "r", encoding="utf-8", newline="") as fh:
        reader = csv.DictReader(fh)
        for row in reader:
            y_vals.append(float(row[y_col]))
            c_vals.append(str(row[cluster_col]))
            if x_col:
                x_vals.append(float(row[x_col]))
    return run_smallg_audit(
        y=y_vals,
        clusters=c_vals,
        x_covariate=x_vals if x_col else None,
        covariate_name=x_col or "x",
        seed=seed,
    )


def _run_demo(seed: int) -> dict:
    # Unbalanced G=9 cluster layout matching [142, 44, 10, 8, 6, 5, 4, 3, 3] (N=225)
    sizes = [142, 44, 10, 8, 6, 5, 4, 3, 3]
    cluster_means_demo = [0.055, 0.140, 0.280, 0.180, 0.120, 0.090, 0.160, 0.210, -0.040]
    y_vals: List[float] = []
    c_vals: List[str] = []
    for idx, (n_g, mu_g) in enumerate(zip(sizes, cluster_means_demo), start=1):
        for j in range(n_g):
            offset = ((j - (n_g - 1) / 2.0) / max(n_g, 1)) * 0.02
            y_vals.append(mu_g + offset)
            c_vals.append(f"Archive_{idx}")
    stats_res = run_smallg_audit(y_vals, c_vals, seed=seed)
    swc_res = audit_swc_text(DEMO_SWC_C1)
    return {
        "demo": True,
        "stats_audit": stats_res,
        "swc_audit_C1": swc_res,
    }


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        prog="smallg-swc-gate",
        description="Small-G unbalanced cluster inference & L-Measure SWC topology audit gate.",
    )
    parser.add_argument("--mode", choices=["demo", "stats", "swc"], default="demo")
    parser.add_argument("--csv", help="Input CSV path for --mode stats")
    parser.add_argument("--y-col", default="delta_pa", help="Outcome column name")
    parser.add_argument("--cluster-col", default="archive", help="Cluster column name")
    parser.add_argument("--x-col", default=None, help="Optional covariate column (e.g., d_logL or delta_len)")
    parser.add_argument("--swc", help="Input SWC path for --mode swc")
    parser.add_argument(
        "--compartments",
        default=None,
        help="Optional comma-separated SWC compartment types for --mode swc (e.g. '2,3,4', '3', '4')",
    )
    parser.add_argument(
        "--fold-multifurc",
        action="store_true",
        help="Fold >2-way neurite multifurcations into PA (U203 kosu3 convention) instead of excluding",
    )
    parser.add_argument("--seed", type=int, default=20261223)
    parser.add_argument("--out", default=None, help="Optional JSON output file path")
    args = parser.parse_args(argv)

    if args.mode == "demo":
        result = _run_demo(args.seed)
    elif args.mode == "stats":
        if not args.csv:
            parser.error("--csv is required for --mode stats")
        result = _run_stats_csv(args.csv, args.y_col, args.cluster_col, args.x_col, args.seed)
    else:
        if not args.swc:
            parser.error("--swc is required for --mode swc")
        text = Path(args.swc).read_text(encoding="utf-8")
        result = audit_swc_text(
            text,
            compartment_types=_parse_compartments(args.compartments),
            exclude_multifurc=not args.fold_multifurc,
        )

    payload = json.dumps(result, indent=2, sort_keys=True)
    if args.out:
        Path(args.out).write_text(payload + "\n", encoding="utf-8")
    else:
        print(payload)

    if args.mode == "swc" and str(result.get("status", "")).startswith("FAIL"):
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
