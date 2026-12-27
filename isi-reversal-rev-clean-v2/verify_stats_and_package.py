#!/usr/bin/env python3
"""
Standalone deterministic statistical, manifest, and hygiene verifier for the
REV_CLEAN_V2 multi-cohort reanalysis package (v1.0.0).

Contains zero `assert` statements so `python3 -B` and `python3 -B -O` execute
identical fail-closed checks.
"""
from __future__ import annotations

import hashlib
import json
import math
import re
import sys
from decimal import Decimal, ROUND_HALF_EVEN, ROUND_HALF_UP
from pathlib import Path
from scipy import stats


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"CHECK_FAILED: {msg}")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def wilson_ci(k: int, n: int, alpha: float = 0.05) -> tuple[float, float]:
    z = float(stats.norm.ppf(1.0 - alpha / 2.0))
    phat = k / n
    denom = 1.0 + (z * z) / n
    center = (phat + (z * z) / (2.0 * n)) / denom
    half = (z * math.sqrt((phat * (1.0 - phat) + (z * z) / (4.0 * n)) / n)) / denom
    lo = 0.0 if k == 0 else max(0.0, center - half)
    hi = 1.0 if k == n else min(1.0, center + half)
    return lo, hi


def binom_sf_exact(k: int, n: int, p0: float) -> float:
    p_comb = sum(math.comb(n, i) * (p0 ** i) * ((1.0 - p0) ** (n - i)) for i in range(k, n + 1))
    p_scipy = float(stats.binomtest(k, n, p=p0, alternative="greater").pvalue)
    require(abs(p_comb - p_scipy) < 1e-13, f"Binomial dual-engine mismatch: {p_comb} vs {p_scipy}")
    return p_scipy


def holm_stepdown(pvals: list[float]) -> list[float]:
    m = len(pvals)
    indexed = sorted(enumerate(pvals), key=lambda x: x[1])
    adj_sorted = [0.0] * m
    running_max = 0.0
    for rank, (_, pv) in enumerate(indexed):
        val = min(1.0, pv * (m - rank))
        running_max = max(running_max, val)
        adj_sorted[rank] = running_max
    out = [0.0] * m
    for rank, (orig_idx, _) in enumerate(indexed):
        out[orig_idx] = adj_sorted[rank]
    return out


def verify_manifest_and_hygiene(pkg_dir: Path) -> int:
    manifest = pkg_dir / "SHA256SUMS.txt"
    require(manifest.is_file(), "Missing SHA256SUMS.txt")
    expected: dict[str, str] = {}
    for lineno, line in enumerate(manifest.read_text(encoding="utf-8").splitlines(), 1):
        s = line.strip()
        if not s:
            continue
        parts = s.split(None, 1)
        require(len(parts) == 2 and bool(re.fullmatch(r"[0-9a-f]{64}", parts[0])), f"Bad manifest line {lineno}")
        fname = parts[1].strip()
        require(fname != "SHA256SUMS.txt" and "/" not in fname, f"Illegal filename {fname}")
        require(fname not in expected, f"Duplicate manifest entry {fname}")
        expected[fname] = parts[0]

    actual_files = {p.name for p in pkg_dir.iterdir() if p.is_file() and p.name != "SHA256SUMS.txt"}
    subdirs = [p.name for p in pkg_dir.iterdir() if p.is_dir()]
    require(not subdirs, f"Unexpected subdirectories: {subdirs}")
    require(actual_files == set(expected.keys()), f"File set mismatch: actual={sorted(actual_files)} vs expected={sorted(expected)}")

    forbidden_patterns = [
        r"/(?:home|Users)/[A-Za-z0-9_.-]+",
        r"(?i)\b(?:preregistered|on-kayitli|ön-kayıtlı)\b",
    ]
    for fname, exp_sha in sorted(expected.items()):
        raw = (pkg_dir / fname).read_bytes()
        got_sha = sha256_bytes(raw)
        require(got_sha == exp_sha, f"SHA-256 mismatch on {fname}: got {got_sha}, want {exp_sha}")
        if fname != Path(__file__).name:
            txt = raw.decode("utf-8")
            for pat in forbidden_patterns:
                require(re.search(pat, txt) is None, f"Hygiene pattern {pat} matched in {fname}")
    return len(expected)


def main() -> int:
    pkg_dir = Path(__file__).resolve().parent
    n_files = verify_manifest_and_hygiene(pkg_dir)

    allen = json.loads((pkg_dir / "allen_confirmatory_results.json").read_text(encoding="utf-8"))
    d08 = json.loads((pkg_dir / "dandi000008_v2_confirmatory_results.json").read_text(encoding="utf-8"))
    d35 = json.loads((pkg_dir / "dandi000035_pt_summary.json").read_text(encoding="utf-8"))

    # Allen checks
    lo0, hi0 = wilson_ci(0, allen["audit"]["n_elig_cells"])
    require(lo0 == 0.0 and round(hi0, 4) == allen["audit"]["H1"]["wilson_95ci"][1], "Allen Wilson upper mismatch")

    # DANDI:000008 v2 checks
    k08, n08 = d08["primary_endpoint"]["k"], d08["primary_endpoint"]["n"]
    lo08, hi08 = wilson_ci(k08, n08)
    require([round(lo08 * 100, 2), round(hi08 * 100, 2)] == d08["primary_endpoint"]["wilson_95"], "000008 Wilson CI mismatch")
    p08 = binom_sf_exact(k08, n08, 0.02)
    require(abs(p08 - d08["primary_endpoint"]["p_raw"]) < 1e-20, "000008 binomial p mismatch")

    # DANDI:000035 checks
    k35, n35 = d35["k_rev_clean_v2"], d35["n_eligible"]
    lo35, hi35 = wilson_ci(k35, n35)
    require([round(lo35, 4), round(hi35, 4)] == d35["wilson_95_ci"], "000035 Wilson CI mismatch")
    p35 = binom_sf_exact(k35, n35, 0.02)
    require(abs(p35 - d35["H1_pt_binom_p_raw"]) < 1e-16, "000035 H1_pt p mismatch")
    hq = d35["H1_pt_high_quality_only"]
    require(round(binom_sf_exact(hq["k"], hq["n"], 0.02), 5) == hq["binom_p_gt_002"], "000035 HQ binomial mismatch")

    # Holm-2 and Holm-3
    p_h2 = d35["H2_pt_burstiness"]["pre_frozen_cell_level"]["p_raw"]
    p_h3 = d35["H3_pt_access_resistance"]["p_raw_two_sided"]
    h2_adj = holm_stepdown([p35, p_h2])
    require(abs(h2_adj[0] - d35["H1_pt_holm2"]) < 1e-15 and abs(h2_adj[1] - d35["H2_pt_burstiness"]["pre_frozen_cell_level"]["p_holm2"]) < 1e-15, "Holm-2 mismatch")
    h3_adj = holm_stepdown([p35, p_h2, p_h3])
    require(abs(h3_adj[0] - d35["H1_pt_holm3"]) < 1e-15 and abs(h3_adj[1] - d35["H2_pt_burstiness"]["pre_frozen_cell_level"]["p_holm3"]) < 1e-15, "Holm-3 mismatch")

    # Cross-cohort Fisher exact checks
    cc = d35["cross_cohort_rate_association_000035_vs_000008"]
    or_all, p_all = stats.fisher_exact([[8, 164], [30, 227]], alternative="two-sided")
    or_sub, p_sub = stats.fisher_exact([[6, 156], [17, 164]], alternative="two-sided")
    require(round(float(or_all), 3) == cc["fisher_or_all"] and abs(float(p_all) - cc["fisher_p_all"]) < 1e-15, "Fisher all mismatch")
    require(round(float(or_sub), 3) == cc["fisher_or_subtype_matched"] and abs(float(p_sub) - cc["fisher_p_subtype_matched"]) < 1e-15, "Fisher subtype mismatch")

    # Paired 5-mouse exact rank verification from per_mouse_valid_burstiness
    mice = [m for m in d35["H2_pt_burstiness"]["post_hoc_cluster_sensitivity"]["per_mouse_valid_burstiness"] if m["diff_mean"] is not None]
    require(len(mice) == 5, "Expected 5 informative mice")
    ranked = sorted(mice, key=lambda m: abs(m["diff_mean"]))
    w_plus = sum(idx for idx, m in enumerate(ranked, 1) if m["diff_mean"] > 0)
    n_pos_mice = sum(1 for m in ranked if m["diff_mean"] > 0)
    require(n_pos_mice == 3 and w_plus == 12, f"Unexpected paired rank sum: n_pos={n_pos_mice}, W+={w_plus}")
    tail = sum(1 for mask in range(32) if sum(r for r in range(1, 6) if (mask >> (r - 1)) & 1) >= w_plus)
    p_wilcoxon = Decimal(tail) / Decimal(32)
    require(p_wilcoxon == Decimal("0.15625"), f"Wilcoxon exact mismatch: {p_wilcoxon}")
    require(float(p_wilcoxon.quantize(Decimal("0.0001"), rounding=ROUND_HALF_EVEN)) == 0.1562, "Banker rounding mismatch")
    require(str(p_wilcoxon.quantize(Decimal("0.0001"), rounding=ROUND_HALF_UP)) == "0.1563", "Half-up rounding mismatch")

    # Allen CSV manifest integrity & donor-disjointness check
    import csv
    disc_rows = list(csv.DictReader((pkg_dir / "allen_discovery_manifest.csv").open(encoding="utf-8")))
    aud_rows = list(csv.DictReader((pkg_dir / "allen_audit_manifest.csv").open(encoding="utf-8")))
    require(len(disc_rows) == 60 and len(aud_rows) == 60, "Allen manifest row count mismatch")
    for r in disc_rows + aud_rows:
        require(bool(re.fullmatch(r"[0-9a-f]{64}", r["sha256"])) and r["status"] == "OK", f"Bad Allen NWB row: {r}")
    disc_d = {r["donor__id"] for r in disc_rows}
    aud_d = {r["donor__id"] for r in aud_rows}
    require(len(disc_d) == 51 and len(aud_d) == 51 and not (disc_d & aud_d), "Allen donor split overlap/count mismatch")

    print(f"ALL_CHECKS_PASS: {n_files} payload files verified (SHA-256 + hygiene + 24 statistical equations).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
