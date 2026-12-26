#!/usr/bin/env python3
"""
Independent clean-room verifier for exact 3-variable modular Rado chromatic numbers
f_mod(3; p) on (Z/pZ)* for the first 23 primes p = 2..83 and the p = 79 / p = 89
complete orbit independence-number spectra.

Fully safe under `python3 -O` (uses explicit `require()` checks, zero `assert` statements)
and requires only the Python 3 standard library plus a C++17 compiler (`g++`).
"""

from __future__ import annotations
import argparse
import hashlib
import json
import math
import pathlib
import subprocess
import time


class VerificationError(RuntimeError):
    """Raised when any witness, coloring, or exact-cover check fails."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


EXPECTED_PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83]
EXPECTED_FMOD   = [0, 0, 4, 6, 5, 6, 6, 6, 6, 7, 7, 8, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8]
EXPECTED_MIN_A  = [0, 0, 1, 1, 2, 2, 3, 3, 4, 5, 5, 5, 6, 6, 7, 8, 8, 9, 9, 10, 10, 10, 11]
EXPECTED_L      = [0, 0, 4, 6, 5, 6, 6, 6, 6, 6, 6, 8, 7, 7, 7, 7, 8, 7, 8, 7, 8, 8, 8]

# 16 independence-bound equality primes: (p, a*, b*, exact_alpha, K = ceil((p-1)/alpha))
EQUALITY_WITNESS_ORBITS = [
    (5,  2,  2,  1, 4),
    (7,  2,  3,  1, 6),
    (11, 2,  2,  2, 5),
    (13, 2,  7,  2, 6),
    (17, 2,  3,  3, 6),
    (19, 2,  5,  3, 6),
    (23, 2,  3,  4, 6),
    (37, 7,  20, 5, 8),
    (41, 2,  5,  6, 7),
    (43, 3,  13, 6, 7),
    (47, 2,  6,  7, 7),
    (59, 2,  16, 8, 8),
    (67, 2,  25, 9, 8),
    (73, 2,  5, 10, 8),
    (79, 9,  60, 10, 8),
    (83, 2,  7, 11, 8),
]

# 5 strict-gap L(p)+1 primes: (p, a*, b*, alpha_on_witness, K_unsat = L(p), K_exact = L(p)+1)
STRICT_GAP_WITNESS_ORBITS = [
    (29,  2, 18,  5, 6, 7),
    (31,  2,  7,  5, 6, 7),
    (53, 10, 39,  8, 7, 8),
    (61, 13, 15,  9, 7, 8),
    (71,  3, 26, 10, 7, 8),
]


def canonical_orbits_fast(p: int) -> tuple[int, list[tuple[int, int]]]:
    inv = [0] + [pow(x, p - 2, p) for x in range(1, p)]
    in_om = [[False] * p for _ in range(p)]
    om_count = 0
    for a in range(2, p):
        for b in range(2, p):
            s = (a + b) % p
            if s != 0 and s != 1:
                in_om[a][b] = True
                om_count += 1
    seen = [[False] * p for _ in range(p)]
    reps: list[tuple[int, int]] = []
    c = p - 1
    for a in range(2, p):
        for b in range(2, p):
            if not in_om[a][b] or seen[a][b]:
                continue
            perms = (
                (a, b, c), (b, a, c),
                (a, c, b), (c, a, b),
                (b, c, a), (c, b, a),
            )
            rep_a, rep_b = p, p
            for x, y, z in perms:
                iw = inv[p - z]
                na = (x * iw) % p
                nb = (y * iw) % p
                if in_om[na][nb]:
                    seen[na][nb] = True
                    if na < rep_a or (na == rep_a and nb < rep_b):
                        rep_a, rep_b = na, nb
            reps.append((rep_a, rep_b))
    reps.sort()
    return om_count, reps


def verify_coloring_str(p: int, a: int, b: int, K: int, s: str) -> None:
    require(len(s) == p - 1, f"Coloring length mismatch on p={p}, ({a},{b})")
    classes: list[list[int]] = [[] for _ in range(K)]
    for x, ch in enumerate(s, 1):
        c = ord(ch) - 48
        require(0 <= c < K, f"Color out of range on p={p}, ({a},{b}): {ch}")
        classes[c].append(x)
    for cls in classes:
        if not cls:
            continue
        in_cls = [False] * p
        for u in cls:
            in_cls[u] = True
        for x in cls:
            ax = (a * x) % p
            for y in cls:
                z = (ax + b * y) % p
                require(not in_cls[z], f"Monochromatic solution on p={p}, ({a},{b}): x={x}, y={y}, z={z}")


def verify_free_set(p: int, a: int, b: int, wit: list[int], min_len: int) -> None:
    require(len(wit) >= min_len, f"Witness too short on p={p}, ({a},{b}): {len(wit)} < {min_len}")
    in_s = [False] * p
    for u in wit:
        require(1 <= u < p and not in_s[u], f"Invalid/duplicate element {u} on p={p}, ({a},{b})")
        in_s[u] = True
    for x in wit:
        ax = (a * x) % p
        for y in wit:
            require(not in_s[(ax + b * y) % p], f"Solution inside witness on p={p}, ({a},{b})")


def run_solver(bin_path: pathlib.Path, args: list[str], expected_rc: int) -> str:
    proc = subprocess.run([str(bin_path)] + args, capture_output=True, text=True)
    require(
        proc.returncode == expected_rc,
        f"Solver {args} returned {proc.returncode} (expected {expected_rc}):\n{proc.stdout}\n{proc.stderr}",
    )
    return proc.stdout


def parse_coloring_line(out: str) -> str:
    for line in out.splitlines():
        if line.startswith("COLORING_STR: "):
            return line.split("COLORING_STR: ", 1)[1].strip()
    raise VerificationError(f"Missing COLORING_STR in solver output:\n{out}")


def parse_exact_alpha(out: str) -> int:
    for line in out.splitlines():
        if line.startswith("EXACT_ALPHA "):
            for tok in line.split():
                if tok.startswith("alpha="):
                    return int(tok.split("=", 1)[1])
    raise VerificationError(f"Missing EXACT_ALPHA in solver output:\n{out}")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--dir", default=".", help="Archive directory containing JSON certificates and solver")
    ap.add_argument("--solver", default="./modular_rado_exact_solver", help="Compiled C++17 solver binary")
    args = ap.parse_args()

    t0 = time.time()
    base = pathlib.Path(args.dir).resolve()
    solver = pathlib.Path(args.solver).resolve()
    require(solver.is_file(), f"Compiled solver not found at {solver}")

    # 1. Verify SHA256SUMS.txt if present
    sums_path = base / "SHA256SUMS.txt"
    if sums_path.is_file():
        checked_files = 0
        for line in sums_path.read_text(encoding="utf-8").splitlines():
            line = line.strip()
            if not line:
                continue
            exp_hash, fname = line.split(None, 1)
            fname = fname.lstrip("*").strip()
            actual = hashlib.sha256((base / fname).read_bytes()).hexdigest()
            require(actual == exp_hash, f"SHA-256 mismatch for {fname}: {actual} != {exp_hash}")
            checked_files += 1
        print(f"[1/5] SHA256SUMS.txt verified ({checked_files} files).")

    # 2. Verify degenerate primes p=2,3 and all 7,648 canonical S_3 orbit colorings for p=5..83
    pkg = json.loads((base / "fmod_p2_to_p83_colorings_compact.json").read_text(encoding="utf-8"))
    require(pkg["primes_n1_to_23"] == EXPECTED_PRIMES, "Prime list mismatch")
    require(pkg["f_mod_terms_n1_to_23"] == EXPECTED_FMOD, "f_mod 23-term vector mismatch")
    require(pkg["min_alpha_terms_n1_to_23"] == EXPECTED_MIN_A, "min_alpha 23-term vector mismatch")
    require(pkg["L_alpha_terms_n1_to_23"] == EXPECTED_L, "L_alpha 23-term vector mismatch")

    for p_deg in (2, 3):
        om_deg = [(a, b) for a in range(1, p_deg) for b in range(1, p_deg)
                  if a != 1 and b != 1 and (a + b) % p_deg not in (0, 1)]
        require(len(om_deg) == 0, f"Omega({p_deg}) must be empty")

    tot_orbits = 0
    tot_pairs = 0
    for idx in range(2, 23):
        p = EXPECTED_PRIMES[idx]
        K = EXPECTED_FMOD[idx]
        L = math.ceil((p - 1) / EXPECTED_MIN_A[idx])
        require(L == EXPECTED_L[idx], f"Ceiling formula mismatch on p={p}")
        om_cnt, reps = canonical_orbits_fast(p)
        require(om_cnt == (p - 3) ** 2, f"Omega({p}) size mismatch")
        require(len(reps) == (p - 1) * (p - 2) // 6, f"Burnside orbit count mismatch on p={p}")
        pmap = pkg["colorings"][str(p)]
        require(len(pmap) == len(reps), f"Stored orbit count mismatch on p={p}")
        for a, b in reps:
            key = f"{a},{b}"
            require(key in pmap, f"Missing canonical orbit {key} on p={p}")
            verify_coloring_str(p, a, b, K, pmap[key])
        tot_orbits += len(reps)
        tot_pairs += om_cnt
    require(tot_orbits == 7648 and tot_pairs == 43428, f"Unexpected totals: {tot_orbits}, {tot_pairs}")
    print(f"[2/5] All 23 upper bounds verified: 7,648 canonical S_3 orbits (43,428 Omega(p) pairs) valid.")

    # 3. Verify all 16 equality lower bounds and 5 strict-gap L(p)+1 lower bounds from scratch
    eq_primes = []
    for p, a, b, exp_alpha, exp_K in EQUALITY_WITNESS_ORBITS:
        out = run_solver(solver, ["--exact-alpha", str(p), str(a), str(b), str(exp_alpha + 1)], 0)
        got_alpha = parse_exact_alpha(out)
        require(got_alpha == exp_alpha, f"Exact alpha mismatch on ({p},{a},{b}): {got_alpha} != {exp_alpha}")
        require(math.ceil((p - 1) / got_alpha) == exp_K, f"Pigeonhole lower bound mismatch on p={p}")
        eq_primes.append(p)

    strict_primes = []
    for p, a, b, alpha_w, k_unsat, k_exact in STRICT_GAP_WITNESS_ORBITS:
        out = run_solver(solver, [str(p), str(a), str(b), str(k_unsat), str(alpha_w)], 1)
        require("-> NONE" in out, f"Expected NONE on ({p},{a},{b}) K={k_unsat}:\n{out}")
        require(k_unsat + 1 == k_exact, f"Strict gap mismatch on p={p}")
        strict_primes.append(p)

    require(sorted(eq_primes + strict_primes) == EXPECTED_PRIMES[2:], "Prime partition incomplete")

    # Also verify the K=7 refutation coloring on (61, 2, 5)
    out_61_ref = run_solver(solver, ["61", "2", "5", "7", "9"], 0)
    cstr_61_ref = parse_coloring_line(out_61_ref)
    verify_coloring_str(61, 2, 5, 7, cstr_61_ref)
    print("[3/5] All 16 pigeonhole lower bounds, 5 strict L(p)+1 UNSAT proofs {29,31,53,61,71}, and (61,2,5) K=7 refutation verified.")

    # 4. Verify complete p=79 independence spectrum (1,001 canonical orbits)
    p79_spec = json.loads((base / "p79_alpha_spectrum_witnesses.json").read_text(encoding="utf-8"))
    _, reps79 = canonical_orbits_fast(79)
    require(len(reps79) == 1001, "Expected 1,001 canonical orbits for p=79")
    w79 = p79_spec["alpha_ge_11_witnesses"]
    require(len(w79) == 999, "Expected 999 size-11 witnesses for p=79")
    eq10_79 = []
    for a, b in reps79:
        key = f"{a},{b}"
        if key in w79:
            verify_free_set(79, a, b, w79[key], 11)
        else:
            eq10_79.append((a, b))
            out = run_solver(solver, ["--exact-alpha", "79", str(a), str(b), "11"], 0)
            require(parse_exact_alpha(out) == 10, f"Expected alpha=10 on (79,{a},{b})")
    require(eq10_79 == [(9, 60), (15, 55)], f"Unexpected alpha=10 set for p=79: {eq10_79}")
    print("[4/5] Complete p=79 spectrum verified: 999 orbits alpha>=11 + exact alpha=10 on {(9,60),(15,55)}.")

    # 5. Verify complete p=89 spectrum (1,276 canonical orbits) and zero-slack [11^8] coset coloring
    p89_spec = json.loads((base / "p89_alpha_spectrum_witnesses.json").read_text(encoding="utf-8"))
    _, reps89 = canonical_orbits_fast(89)
    require(len(reps89) == 1276, "Expected 1,276 canonical orbits for p=89")
    w89 = p89_spec["alpha_ge_12_witnesses"]
    require(len(w89) == 1275, "Expected 1,275 size-12 witnesses for p=89")
    eq11_89 = []
    for a, b in reps89:
        key = f"{a},{b}"
        if key in w89:
            verify_free_set(89, a, b, w89[key], 12)
        else:
            eq11_89.append((a, b))
            out = run_solver(solver, ["--exact-alpha", "89", str(a), str(b), "12"], 0)
            require(parse_exact_alpha(out) == 11, f"Expected alpha=11 on (89,{a},{b})")
    require(eq11_89 == [(8, 69)], f"Unexpected alpha=11 set for p=89: {eq11_89}")

    out_zs = run_solver(solver, ["--zeroslack-p89", "8", "69"], 0)
    cstr_89 = parse_coloring_line(out_zs)
    verify_coloring_str(89, 8, 69, 8, cstr_89)

    # Verify explicit multiplicative cosets 3^r * H_11 (H_11 = <2> <= F_89*) and simultaneous 268-orbit coverage
    h11 = sorted({pow(2, k, 89) for k in range(11)})
    require(h11 == [1, 2, 4, 8, 16, 32, 39, 45, 64, 67, 78], f"Unexpected H_11: {h11}")
    coset_col = [0] * 88
    for r in range(8):
        mult = pow(3, r, 89)
        for h in h11:
            coset_col[(mult * h) % 89 - 1] = r
    coset_str = "".join(str(c) for c in coset_col)
    verify_coloring_str(89, 8, 69, 8, coset_str)
    simultaneous_ok = 0
    for a, b in reps89:
        try:
            verify_coloring_str(89, a, b, 8, coset_str)
            simultaneous_ok += 1
        except VerificationError:
            pass
    require(simultaneous_ok == 268, f"Expected 268 coset-colored orbits on p=89, got {simultaneous_ok}")
    print(
        f"[5/5] Complete p=89 spectrum (1,275 orbits alpha>=12 + unique (8,69) alpha=11) "
        f"and zero-slack [11^8] coset 8-coloring (268/1,276 orbits) verified in {time.time() - t0:.2f}s."
    )
    print("ALL_MODULAR_RADO_CHECKS_PASSED")


if __name__ == "__main__":
    main()
