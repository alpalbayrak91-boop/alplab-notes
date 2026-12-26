# Arbitrarily Large 2-Connected Cubic Graphs Without Cycles of Length Divisible by k (k >= 5): Pure-Init Lean 4 Formalization

- **Former Zenodo Record:** `10.5281/zenodo.25632710` (v1.0.1, published 2026-12-25, retracted under grace period 2026-12-26; supplement to `10.5281/zenodo.25422221`)
- **Original Files (byte-for-byte, including 29-module `KolL/` tarball):** [`./zenodo/`](zenodo/)
- **License:** Documentation and receipts under CC-BY-4.0; Lean 4, Python, and shell code under MIT (`zenodo/LICENSE` and root [`LICENSE`](../LICENSE)).

## What is shown
A self-contained, Mathlib-free (`Init`-only) Lean 4 formalization (`leanprover/lean4:v4.37.0-rc1`, 29 modules, 7,447 lines inside `zenodo/paket_20261225_lm_m0_somut_lean4_zenodo.tar.gz`) proving `KolL.kilit_SomutM0` and `KolL.kilit_SomutM0_N`: for every integer `k >= 5` and every natural number `N`, there exists a finite simple 2-vertex-connected cubic graph on at least `N + 8` vertices containing no simple cycle of length divisible by `k`. This formalizes the `m = 0` avoidance direction of the closing question of Lyngsie and Merker (*Advances in Combinatorics* 2021:3).

## How it was verified
- Clean-room compilation receipt (`zenodo/lean_gate_somut_m0_stdout.txt`) records compilation of all 29 modules from `Init` using only `[propext, Classical.choice, Quot.sound]` (zero `sorry`, `admit`, or `native_decide`), with `3,853` exported declarations accepted by six independent kernels (`Lean default`, `Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`).
- `KolL/KalibrasyonK4.lean` checks non-vacuity of the custom graph and cycle definitions on `K_4`.
- `zenodo/verify_chains_30.py` performs an independent Python DFS cycle-spectrum check across 30 explicit 2-connected cubic graphs (`8 <= |V| <= 58`).
- All 37 extracted tree entries and top-level files verified against `zenodo/SHA256SUMS.txt` (`ee6b20075c1da733437f81e10c72577ec9a4b4577c1acb2dd88ff3f6d67ef40e`).

## What was not verified
- The complementary positive result for `k in {1, 2, 3, 4}` (Chen and Saito 1994; Dean, Lesniak, and Saito 1993) comes from external literature and is not formalized here.
- Non-zero residues (`m >= 1`) and a formal equivalence bridge from the elementary `KolL.Cizge` type to Mathlib's `SimpleGraph.Walk.IsCycle` are not included.
- No external journal peer review or typeset LaTeX/PDF manuscript is included.

## AI contribution
AI reasoning and coding models assisted in drafting the 29 Lean 4 modules, the Python DFS verifier, and the documentation, and ran the six-kernel build checks under Alp Albayrak's direction.
