# X-Ladder Cubic Graphs (G_M): Cycle-Length Characterization in Lean 4

- **Former/Source Zenodo Record:** `10.5281/zenodo.25650981` (2026-12-25)
- **Original Files (byte-for-byte):** [`./zenodo/`](zenodo/)
- **License:** Prose and metadata under CC-BY-4.0; Lean 4 and Python code under MIT (see root [`LICENSE`](../LICENSE)).

## What is shown
For every integer `M >= 1`, the 2-connected cubic X-ladder graph `G_M` (`4M` vertices, `6M` edges) is formalized in Lean 4 + Mathlib (`zenodo/XLadderCycleLengths.lean`, 3,619 lines; `zenodo/XLadderCorollary.lean`, 477 lines). The formalization proves 3-regularity, the exact simple-cycle length set `S_M = {3, 4, 4M} U {4d + 2, 4d + 3 : 1 <= d <= M - 1}`, avoidance of cycles of length divisible by 8 when `M` is odd, a divisibility-by-4 dichotomy, general `mod k` cycle avoidance (`4 | k`, `k >= 8`, `4 | m`, `m != 4 mod k`), 2-vertex-connectivity, and bidirectional equivalence with Mathlib's `SimpleGraph.Walk.IsCycle`.

## How it was verified
- Compiled under `leanprover/lean4:v4.37.0-rc1` (Mathlib `6ebcce37335bcb6bca64596e5d57bb3035648030`) with zero `sorry`, `admit`, or `native_decide`, using only standard axioms `[propext, Classical.choice, Quot.sound]`.
- Exported declaration environment (1,504,482 lines) checked across six independent kernels (`Lean default --trust=0`, `Lean paranoid`, `lean4lean`, `nanoda`, `con-leche --verified`, `con-ron --verified`).
- `zenodo/verify_xladder.py` independently checks `M = 1..9` via Python DFS (matching OEIS `A308579(M+1)`), 2-vertex wire cuts (`M = 2..9`), and Corollary 3.1 tuples (`M = 1..40`, `0 <= k <= 48`).
- File checksums verified 6/6 against Zenodo MD5s and `zenodo/SHA256SUMS.txt`.

## What was not verified
- For `M >= 2`, `G_M` has vertex connectivity 2 (two inter-block wire endpoints separate the graph), so this construction does not address 3-connected cubic `mod k` cycle questions.
- No external journal peer review has occurred, and no typeset LaTeX/PDF paper is included.

## AI contribution
AI reasoning and coding models assisted in drafting the Lean 4 proofs, `verify_xladder.py`, and documentation, and in executing automated multi-kernel checks. Alp Albayrak directed the scope and holds responsibility for the archive.
