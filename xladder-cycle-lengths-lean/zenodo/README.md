# X-Ladder Cubic Graphs (G_M): Complete Cycle-Length Characterization, 2-Connectivity, Mathlib Walk.IsCycle Equivalence, and General mod-k Counterexamples in Lean 4

This archive provides a two-module Lean 4 + Mathlib formalization (`XLadderCycleLengths.lean`, 3,619 lines; `XLadderCorollary.lean`, 477 lines) and an independent brute-force Python verification script (`verify_xladder.py`) for the family of 2-connected cubic **X-ladder** graphs `G_M` (`M >= 1`, `4M` vertices, `6M` edges).

## Contents

| File | Description | SHA-256 |
|---|---|---|
| `XLadderCycleLengths.lean` | Base Lean 4 formalization of `G_M`, 3-regularity, exact cycle-length set `S_M`, and odd-`M` avoidance of cycles of length divisible by 8 (`leanprover/lean4:v4.37.0-rc1`, Mathlib `6ebcce37335bcb6bca64596e5d57bb3035648030`, standard axioms `[propext, Classical.choice, Quot.sound]`, zero `sorry`/`admit`/`native_decide`) | `0a7c1504e3508450b60991d4e44537de1f1113cbeda0c2f784d0056dcf78c4eb` |
| `XLadderCorollary.lean` | Extension module (`import XLadderCycleLengths`) proving general mod-`k` cycle avoidance (`XLadder.cor31`, `XLadder.cor31_no_cycle`, `XLadder.cor31_arbitrarily_large`), exact `M = 2` and `M = 3` cycle spectra, connectivity and 2-connectivity of `G_M`, and bidirectional equivalence with Mathlib's `SimpleGraph.Walk.IsCycle` | `365317ad7d35e6c42f2455948c2e33c99a7c4dbcbdcfa7773c83e690845b6d8b` |
| `verify_xladder.py` | Independent canonical-DFS brute-force checker for 3-regularity, connectivity, 2-connectivity, 2-vertex wire cuts (`M >= 2`), exact cycle-length sets `S_M`, OEIS `A308579(M+1)` simple-cycle counts (`M = 1..9`), and exhaustive `Nat` div/mod checks of Corollary 3.1 (`M = 1..40`, `0 <= k <= 48`, 322 matching tuples) | `b3f71705f5996c9a9207da122d5c9a570e1c904cd0a46033306a5a793a69a393` |
| `zenodo_metadata.json` | Zenodo record metadata | see `SHA256SUMS.txt` |
| `SHA256SUMS.txt` | Cryptographic SHA-256 checksums for all payload files | — |

## Formalized Results

For every integer `M >= 1`, `G_M` is defined on `V(G_M) = Fin M x Fin 4` by `M` copies of `K_{2,2}` connected in series by pairs of parallel wires and closed by one end-edge at each extremity. Define the target length set:

`S_M = {3, 4, 4M} U {4d + 2, 4d + 3 : 1 <= d <= M - 1}`

Both Lean modules compile together (`XLadderCorollary.lean` imports `XLadderCycleLengths.lean`) under `leanprover/lean4:v4.37.0-rc1` (Mathlib commit `6ebcce37335bcb6bca64596e5d57bb3035648030`) with zero `sorry`, zero `admit`, zero `native_decide`, and only the three standard Lean axioms `[propext, Classical.choice, Quot.sound]`:

1. **3-regularity (`XLadder.H1_cubic`, `XLadder.cubic`):** Every vertex of `G_M` (`M >= 1`) has degree 3.
2. **Exact cycle-length inclusion (`XLadder.H2_cycle_lengths`):** Every simple `n`-cycle (`XLadder.Cyc M n c`) in `G_M` satisfies `n in S_M`.
3. **Exact cycle-length realization (`XLadder.H3_realization`):** For every `M >= 1` and every `n in S_M`, there exists a simple `n`-cycle in `G_M`.
4. **Odd-`M` avoidance of multiples of 8 (`XLadder.H4_no_mod_eight`):** Whenever `M` is odd, `G_M` has no simple cycle of length divisible by 8.
5. **Divisibility-by-4 dichotomy and `1 (mod 4)` avoidance (`XLadder.cyc_four_dvd`, `XLadder.cyc_not_one_mod_four`):** Every simple cycle in `G_M` whose length is divisible by 4 has length `4` or `4M`, and no simple cycle in `G_M` has length congruent to `1 (mod 4)`.
6. **General mod-`k` cycle-avoidance corollary (`XLadder.cor31`, `XLadder.cor31_no_cycle`, `XLadder.cor31_arbitrarily_large`):** If `4 | k`, `4 | m`, and `M % (k / 4) = 1 % (k / 4)`, then any simple cycle of length `n` in `G_M` with `n % k = m % k` forces `m % k = 4 % k`. Equivalently, when `m % k != 4 % k`, `G_M` has no simple cycle of length congruent to `m (mod k)`; for every `k >= 8` with `4 | k`, every `m` with `4 | m` and `m % k != 4`, and every `N`, choosing `M = 1 + (k / 4) * N` gives arbitrarily large 2-connected cubic graphs avoiding `m (mod k)` cycles.
7. **Concrete small-`M` characterizations (`XLadder.m2_cycle_lengths_iff`, `XLadder.m3_cycle_lengths_iff`, `XLadder.m3_no_eight_dvd_via_cor31`):** Bidirectional characterizations `(exists c, Cyc 2 n c) <-> n in {3, 4, 6, 7, 8}` for `G_2` and `(exists c, Cyc 3 n c) <-> n in {3, 4, 6, 7, 10, 11, 12}` for `G_3`, plus direct specialization of `cor31` showing no multiple of 8 occurs in `G_3`.
8. **Connectivity and 2-connectivity (`XLadder.G_connected`, `XLadder.G_two_connected`):** For every `M >= 1`, `G_M` is connected and `G_M - w` (`(G M).induce {v | v != w}`) is connected for every vertex `w`.
9. **Bidirectional equivalence to Mathlib `SimpleGraph.Walk.IsCycle` (`XLadder.cyc_iff_exists_walk_isCycle`, `XLadder.walk_isCycle_iff_inS`, `XLadder.walk_isCycle_cor31`, `XLadder.walk_isCycle_no_mod_eight`):** Proves `(exists c : ZMod n -> V M, Cyc M n c) <-> exists (u : V M) (p : (G M).Walk u u), p.IsCycle /\ p.length = n`, transferring the exact `S_M` characterization, Corollary 3.1, and odd-`M` mod-8 avoidance directly to Mathlib's `SimpleGraph.Walk.IsCycle`.

## Multi-Kernel Verification

The exported kernel environment (`lean4export`, 1,504,482 lines covering both `XLadderCycleLengths` and `XLadderCorollary`) was independently re-checked and accepted with exit code `0` by six checkers:

- Lean 4 default kernel (`--trust=0`)
- Lean 4 paranoid kernel
- `lean4lean` (12,511 declarations checked)
- `nanoda`
- `con-leche --verified` (12,514 declarations accepted)
- `con-ron --verified` (12,514 declarations accepted)

## Literature Attribution, Scope Boundary, and OEIS Note

- **Lyngsie–Merker (2021) attribution and scope separation:** Kasper Szabo Lyngsie and Martin Merker, *"Cycle lengths modulo k in large 3-connected cubic graphs"*, *Advances in Combinatorics* 2021:3 (DOI: [10.19086/aic.18971](https://doi.org/10.19086/aic.18971), arXiv:[1904.05076](https://arxiv.org/abs/1904.05076)), introduce the *cross-ladder* construction in Definition 6.1 and prove in Theorem 6.4 the existence of arbitrarily large 2-connected cubic graphs avoiding cycles of length `m (mod k)` when `3 | m`, `3 | k`, and `k >= 12` (the question at the end of Section 6 is unnumbered). The X-ladder family `G_M` formalized here covers the 4-divisibility regime `4 | k`, `k >= 8`, `4 | m`, `m != 4 (mod k)`, extending beyond Theorem 6.4 whenever `3 ∤ k` or `3 ∤ m` (in particular `(m, k) = (0, 8)`), and overlapping it when `12 | k` and `12 | m`. Related mod-`k` cycle-length results appear in Gao, Huo, Liu, and Ma (arXiv:[1904.08126](https://arxiv.org/abs/1904.08126)).
- **Connectivity boundary (2-connected vs. 3-connected):** While `G_1` is isomorphic to `K_4` (3-connected), for every `M >= 2` removing the two inter-block wire endpoints `{(0, 2), (0, 3)}` disconnects `G_M` (`verify_xladder.py` verifies this explicitly for `M = 2..9`). Thus `G_M` (`M >= 2`) has vertex connectivity exactly `2`; it establishes sharp 2-connected cubic counterexamples and shows why 3-connectivity hypotheses cannot be weakened to 2-connectivity in even mod-`k` cycle-existence theorems.
- **OEIS A308579 (no new OEIS sequence claim):** The total number of undirected simple cycles in `G_M` for `M = 1..9` is `7, 22, 55, 124, 265, 550, 1123, 2272, 4573`, matching OEIS [A308579](https://oeis.org/A308579) via `a(M + 1) = (9 * 2^(M + 1) - 6 * (M + 1) - 10) / 2`. No new OEIS sequence claim is made.

## Reproduction

```bash
# 1. Verify cryptographic checksums
sha256sum -c SHA256SUMS.txt

# 2. Run independent brute-force Python checker (M = 1..9 and Corollary 3.1 tuples)
python3 -O -W error verify_xladder.py

# 3. Compile both Lean 4 modules in a Mathlib-enabled Lean 4.37.0-rc1 project
export LEAN_PATH="$PWD:$(lake env printenv LEAN_PATH)"
lake env lean --root=. -o XLadderCycleLengths.olean XLadderCycleLengths.lean
lake env lean --root=. -o XLadderCorollary.olean XLadderCorollary.lean
```

## Authorship, License, and AI Assistance Disclosure

- **Author:** Alp Albayrak (Independent Researcher, Istanbul, Türkiye; ORCID: `0009-0008-9737-4477`).
- **License:** CC-BY-4.0.
- **AI Assistance Disclosure:** AI reasoning and coding models assisted in drafting the Lean 4 proofs, the brute-force verification script, and this documentation, as well as executing automated multi-kernel compilation and audit checks. Alp Albayrak directed the research scope, established the verification and publication standards, and takes sole responsibility for this record. This technical note has not undergone external journal peer review.
