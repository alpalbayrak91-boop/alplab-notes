# Effective Long-Column Strips for Sundaram's Conjecture (v1.0.2)

- **Former/Source Zenodo Record:** `10.5281/zenodo.25637165` (2026-12-25)
- **Original Files (byte-for-byte):** [`./zenodo/`](zenodo/)
- **License:** Prose and logs under CC-BY-4.0; Lean 4 and Python code under MIT (see root [`LICENSE`](../LICENSE)).

## What is shown
This summary note and partial verification archive examines long-column partitions `lambda = (n - kappa, alpha)'` for Sundaram's conjecture on partial row sums of the symmetric group character table. It provides: (1) a pure Lean 4 Core formalization (`zenodo/sundaram_revlex_mono.lean`, 0 Mathlib imports) of reverse-lexicographic insertion monotonicity and the Hockey-Stick identity; (2) summary statements for unconditional closure of `kappa in {2, 3, 4}` and an unconditional hook-family strip `kappa <= (1/2) ln n` (Theorem 8C); and (3) a reduction of `T_4` positivity (and the general-`alpha` strip, Theorem 8D) to one open block (`D-Interior`: odd `k >= 19`, odd `b in [3, k - 2]`, `N >= k + 1 + b`), alongside documented breakdown counterexamples.

## How it was verified
- `zenodo/sundaram_revlex_mono.lean` compiles cleanly in pure Lean 4 Core (`zenodo/lean_verify_stdout.txt`, exit code 0, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`).
- Zero-dependency Python verifier `zenodo/verify_sundaram_effective_strip.py` (`zenodo/python_repro_stdout.txt`) checks six finite blocks: DP positivity of `T_4(m, tau)` for `m in [5, 35]`, base cases up to `N <= 3700`, obstruction witnesses, and the hook-family identity for `kappa in [1, 12]`.
- File checksums verified 9/9 against Zenodo MD5s and `zenodo/SHA256SUMS.txt`.

## What was not verified
- This v1.0.2 archive is a research summary note, **not** a complete self-contained proof paper: full proofs of Theorems 1-8D, full `kappa <= 4` finite transcripts, and the 112 cyclotomic certificates of Theorem 2-T are not bundled here.
- Theorem 8D remains conditional on the open `(D-Interior)` block in v1.0.2.
- No external peer review or typeset LaTeX/PDF manuscript is included.

## AI contribution
Large language models assisted with proof drafting, Lean 4 formalization, and Python verification scripts under Alp Albayrak's direction and responsibility.
