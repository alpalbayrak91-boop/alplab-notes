# Sublinear Refutation of Linear Lower Bounds for Consecutive Even Cycle Runs in 3-Connected Cubic Graphs

- **Former/Source Zenodo Record:** `10.5281/zenodo.25634301` (v1.0.1, 2026-12-25)
- **Original Files (byte-for-byte):** [`./zenodo/`](zenodo/)
- **License:** Prose and JSON certificates under CC-BY-4.0; Python and Lean 4 code under MIT (see root [`LICENSE`](../LICENSE)).

## What is shown
For an edge `e` of a simple 3-connected cubic graph, let `RE(e)` be the maximum length of a run of consecutive even cycle lengths through `e`, and let `r(n) = min RE(e)` (with `r_b(n)` restricted to bipartite graphs). While exhaustive census for `n = 4..22` matches `r(n) <= floor(n/6) + 1` and `r_b(n) <= floor(n/4) + 1`, this note refutes the corresponding linear lower-bound conjectures along infinite families built by iterated 3-sums from the Petersen graph (`n_k = 10 * 9^(k-1)`, refuting linearity for `k >= 10`) and the 50-vertex bipartite non-Hamiltonian Georges-Kelmans graph `GK50` (`n_k = 50 * 49^(k-1)`, refuting linearity for `k >= 17`). Includes explicit `G2` JSON certificates (`n = 90` and `n = 2450`), a Menger-based proof of `RE(e) >= 1`, and the 5-vertex Bowtie counterexample to a naive coset argument.

## How it was verified
- `zenodo/verify_r1_r2_seeds.py` checks the Petersen seed and `GK50` (cubic, bipartite `25+25`, girth 6, `0/1225` separating pairs, non-Hamiltonian via embedded C++17 backtracking).
- `zenodo/generate_g2_certificates.py` constructs and validates `r1_g2_n90_certificate.json` (`n = 90`, `0/4005` separating pairs) and `r2_g2_n2450_certificate.json` (`n = 2450`, bipartite `1225+1225`).
- `zenodo/Mod8Refutation.lean` (Pure-Init Lean 4, 0 Mathlib, 0 `sorry`, 12 theorems) verifies the arithmetic thresholds (`k >= 10`, `k >= 17`), Lemma 1.6, and Bowtie parity checks.
- File checksums verified 9/9 against Zenodo MD5s and `zenodo/SHA256SUMS.txt`.

## What was not verified
- The 3-sum graph operation, circumference recurrence, and non-Hamiltonicity of `GK50` are proved classically and checked by Python/C++, not formalized in Lean 4 (Lean covers the arithmetic and finite parity lemmas).
- Whether `r(n) -> infinity`, `r_b(n) -> infinity`, `RE(e) >= 2` (`G != K_4`), and universal `0 mod 8` cycles in 3-connected cubic graphs hold remain open.
- No external journal peer review or typeset LaTeX/PDF manuscript is included.

## AI contribution
AI models assisted with literature checks, 3-sum construction search, Python/C++ verification scripts, Lean 4 arithmetic proofs, and note drafting under Alp Albayrak's direction.
