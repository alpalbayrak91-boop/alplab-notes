# Sublinear Refutation of Linear Lower Bounds for Consecutive Even Cycle Runs in 3-Connected Cubic Graphs

**Author:** Alp Albayrak (Independent Researcher, Istanbul, Türkiye)  
**Date:** 25 December 2026  
**Status:** Working draft / pre-review research note (not yet peer-reviewed)

## Abstract

For an edge `e` of a simple 3-connected cubic graph `G`, let `C(e)` be the set of lengths of simple cycles containing `e`, and let `RE(e)` be the maximum number of consecutive even integers `L, L+2, ..., L+2(k-1)` contained in `C(e)`. Define `r(n) = min RE(e)` over all `n`-vertex 3-connected cubic graphs and all edges `e`, and let `r_b(n)` be the corresponding minimum over bipartite 3-connected cubic graphs. Exhaustive computation up to `n = 22` (covering all 5,909,292 3-connected cubic graphs and 3,599 bipartite 3-connected cubic graphs at `n = 22`) shows exact agreement with the proved upper bounds `r(n) <= floor(n/6) + 1` and `r_b(n) <= floor(n/4) + 1`. We prove, however, that both corresponding linear lower bounds fail along explicit infinite sequences of vertex counts: using iterated 3-sum constructions seeded by the Petersen graph (`n_k = 10 * 9^(k-1)`) and the 50-vertex bipartite non-Hamiltonian Georges–Kelmans graph `GK50` (`n_k = 50 * 49^(k-1)`), we obtain `r(n_k) <= floor(9 * 8^(k-1) / 2) - 1 < floor(n_k / 6) + 1` for all `k >= 10` (exponent `log_9(8) ≈ 0.94639`) and `r_b(n_k) <= 24 * 47^(k-1) - 1 < floor(n_k / 4) + 1` for all `k >= 17` (exponent `log_49(47) ≈ 0.98929`). We give a self-contained classical proof (Lemmas R-A, R-B, R-C), repair the proof of the universal lower bound `RE(e) >= 1` via Menger's theorem (exhibiting the 5-vertex Bowtie counterexample to a cycle-space coset argument), and provide reproducible Python/C++ seed and `G2` structural certificates together with a Pure-Init Lean 4 arithmetic verification module. Whether `r(n) -> infinity`, `r_b(n) -> infinity`, `RE(e) >= 2` (`G != K_4`), and the existence of `0 mod 8` cycles hold in general remains open.

## 1. Definitions and Motivation

Let `G = (V, E)` be a simple, 3-vertex-connected, cubic (3-regular) graph on an even number `n = |V|` of vertices. For each edge `e ∈ E(G)`, define:
- `C(e) := { |C| : C is a simple cycle in G with e ∈ E(C) }`.
- `RE(e) := max { k >= 0 : there exists even L >= 2 such that L, L+2, ..., L+2(k-1) ∈ C(e) }`.
- `r(n) := min { RE(e) : G is 3-connected cubic on n vertices, e ∈ E(G) }`.
- `r_b(n) := min { RE(e) : G is bipartite 3-connected cubic on n vertices, e ∈ E(G) }`.
- An edge `e` is called **bad8** if `C(e)` contains no multiple of 8. Since any four consecutive even integers include a multiple of 8, every bad8 edge satisfies `RE(e) <= 3`; conversely, if `r(n) >= 4` for a given `n`, then every edge of every `n`-vertex 3-connected cubic graph lies on a cycle of length `0 mod 8`, connecting `RE(e)` to the modulo-`k` cycle problem of Lyngsie and Merker [5] and consecutive even cycle theorems [4].

## 2. Exhaustive Small-n Census (`n = 4, 6, ..., 22`)

Exhaustive enumeration of all 3-connected cubic graphs on `n <= 22` vertices (generated via `nauty-geng -c -C -d3 -D3` and filtered by 3-edge-connectivity, which coincides with 3-vertex-connectivity for cubic graphs; cross-checked independently for `n <= 14` using `networkx.node_connectivity >= 3` and `all_simple_paths`) yields the following exact table:

| n | Biconnected cubic | 3-connected cubic | Bipartite 3-conn. | Total edges | r(n) | r_b(n) | bad8 edges | bad8 graphs |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 1 | 1 | 0 | 6 | 1 | — | 6 (trivial) | 1 |
| 6 | 2 | 2 | 1 | 18 | 2 | 2 | 18 (trivial) | 2 |
| 8 | 5 | 4 | 1 | 48 | 2 | 3 | 0 | 0 |
| 10 | 18 | 14 | 2 | 210 | 2 | 3 | 0 | 0 |
| 12 | 81 | 57 | 4 | 1,026 | 3 | 4 | 0 | 0 |
| 14 | 480 | 341 | 11 | 7,161 | 3 | 4 | 56 | 28 |
| 16 | 3,874 | 2,828 | 31 | 67,872 | 3 | 5 | 15 | 7 |
| 18 | 39,866 | 30,468 | 123 | 822,636 | 4 | 5 | 0 | 0 |
| 20 | 497,818 | 396,150 | 592 | 11,884,500 | 4 | 6 | 0 | 0 |
| 22 | 7,187,627 | 5,909,292 | 3,599 | 195,006,636 | 4 | 6 | 0 | 0 |

Note that the sequence of 3-connected cubic graph counts `1, 2, 4, 14, 57, 341, 2828, 30468, 396150, 5909292` matches OEIS A204198 [6]. Throughout `n = 4..22`, `r(n) = floor(n/6) + 1` and `r_b(n) = floor(n/4) + 1` hold with exact equality, and bad8 edges appear only at `n = 14` (28 graphs, 56 edges; 27 with a nontrivial 3-edge cut and 1 cyclically 4-edge-connected) and `n = 16` (7 graphs, 15 edges; all with a nontrivial 3-edge cut), vanishing for `n ∈ {18, 20, 22}`.

## 3. Upper Bounds and Universal Lower Bound `RE(e) >= 1`

### Theorem T1 (General upper bound)
For every even `n >= 6`, `r(n) <= floor(n/6) + 1`.

*Proof outline.* Set `V = n/2 + 2 >= 5` and let `T_V = P_V^3` be the 3rd power of the path on `{0, ..., V-1}` (edges `|i-j| <= 3`). `T_V` is maximal planar and 3-connected with `3V-6` edges and `2V-4 = n` faces, so its planar dual `G_V` is simple, 3-connected, cubic, and `n`-vertex. Let `e ∈ E(G_V)` be dual to `f = (0,2) ∈ E(T_V)`. By planar bond-cycle duality, simple cycles through `e` in `G_V` correspond to bonds `delta(A)` in `T_V` with `0 ∈ A`, `2 ∉ A`, and both `T_V[A]` and `T_V[V \ A]` connected. The odd-degree vertices of `T_V` are `{0, 4}` when `V = 5` (since vertices `2` and `V-3` coincide at the degree-4 vertex `2`) and `{0, 2, V-3, V-1}` when `V >= 6`. For `V = 5` (`n = 6`, where `G_5` is the triangular prism), parity of `{0, 4}` with `0 ∈ A` forces `4 ∈ A` and yields only the even bond lengths `{4, 6}`, giving `2 = floor(6/6) + 1` distinct even lengths. For `V >= 6`, writing `x_i = 1_{i ∉ A}` and `e_i = x_i XOR x_{i+1}` (`i = 0, ..., V-2`), parity of odd-degree vertices `{0, 2, V-3, V-1}` forces `x_{V-3} != x_{V-1}` whenever `|delta(A)|` is even, and connectedness forces every maximal constant run of `x` to have length 1 or 2 (so `e` contains no `00`). Writing `e = 1^{a_0} 0 1^{a_1} 0 ... 0 1^{a_k}` (`k >= 1`), direct edge counting gives `|delta(A)| = n - D` where `D = 2k - b - u - u_int` (`b = 1_{a_0=0} + 1_{a_k=0} <= 2`, `u = #{i : a_i = 1}`, `u_int = #{1 <= i <= k-1 : a_i = 1}`). Partitioning the `k+1` blocks into `b` zeros, `u` ones, and `m = k + 1 - u - b` blocks of size `>= 2` yields `3D <= 2(V-2)` (verified formally in `Mod8Refutation.lean` as `t1_lemma_1_6`). Since `D` is even, `D <= 2 * floor((V-2)/3) = 2 * floor(n/6)`, so every even cycle through `e` has length in `[n - 2 * floor(n/6), n]`, containing at most `floor(n/6) + 1` even lengths. QED.

### Theorem T2 (Bipartite upper bound)
For every even `n >= 6`, `r_b(n) <= floor(n/4) + 1`.

*Proof outline.* For `n = 6 + 4m` (`m >= 0`), set `K_0 := K_{3,3}` (base case `m = 0`, `n = 6`, with any edge `e = a_0 b_0`) and for `m >= 1` let `K_m` be the linear 3-sum chain of `m+1` copies of `K_{3,3}` with a single spanning edge `e = a_0 b_0` connecting the two end caps; for `n = 8 + 4m` (`m >= 0`), let `Q_m` be the linear 3-sum chain of `Q_3` with `m` copies of `K_{3,3}`. By Lemma R-A below, every `K_m` and `Q_m` is simple, cubic, bipartite, and 3-connected. For `m = 0` (`K_0 = K_{3,3}`), bipartiteness gives `dist_{K_0 - e}(a_0, b_0) = 3 = n/2` and the cycles through `e` have lengths `{4, 6}` (count `2 = floor(6/4) + 1`); for `m >= 1`, deleting `e` forces every `a_0`–`b_0` path to cross both end-gadgets and (when `m >= 2`; empty chain for `m = 1`) traverse the chain of `m-1` intermediate `K_{2,2}` layers, giving `dist_{K_m - e}(a_0, b_0) = 2m + 3 = n/2` for all `m >= 0`, and analogously `dist_{Q_m - e}(u_0, b_0) = 2m + 3 = n/2 - 1`. Because `K_m, Q_m` are bipartite, all cycles through `e` are even and lie in `[n/2 + 1, n]` (for `K_m`) or `[n/2, n]` (for `Q_m`), giving at most `floor(n/4) + 1` even lengths. QED.

### Theorem T3 (Universal lower bound `RE(e) >= 1` and coset erratum)
Every edge `e = uv` of every 3-connected cubic graph `G` lies on at least one simple even cycle; hence `RE(e) >= 1`.

*Remark (Why a cycle-space coset proof fails).* A tempting shortcut claims that because `H = G - e` is non-bipartite (when `G` is non-bipartite) and `e` is not a bridge, the coset `C_0 + Z_1(H)` in the `F_2`-cycle space `Z_1(G)` contains an element of even cardinality, hence an even cycle through `e`. This is invalid: elements of `Z_1(G)` are **Eulerian subgraphs** (edge-disjoint unions of simple cycles), not necessarily single simple cycles. In the 5-vertex **Bowtie graph** (two triangles `(0,1,2)` and `(2,3,4)` sharing vertex `2`, with `e = (0,1)`), `G` and `H = G - e` are non-bipartite, `e` is not a bridge, and `T_1 XOR T_2` is a 6-edge even element of `C_0 + Z_1(H)`, yet the unique simple cycle through `e` is `T_1` of length 3, so `RE(e) = 0` (verified in `Mod8Refutation.lean` as `bowtie_no_even_cycle_len4`, `bowtie_no_even_cycle_len6`).

*Valid proof (Menger + Odd Cycle + Cubic Parity).* If `G` is bipartite, 3-connectivity ensures `e` lies on a simple cycle, which must be even. Suppose `G` is non-bipartite. First, `H = G - e` is also non-bipartite: if `H` had a bipartition `(A, B)`, then `u, v` have degree 2 in `H` and all other vertices have degree 3. If `u, v` lay in the same part `A`, counting edges would give `3|A| - 2 = 3|B|`, impossible modulo 3 (`t3_cubic_parity_same_side`); if `u ∈ A, v ∈ B`, then `3|A| - 1 = 3|B| - 1`, and restoring `e = uv` would keep `G` bipartite, contradiction. Hence `H` contains a simple odd cycle `C`. Next, because `G` is 3-vertex-connected, for every `x ∈ V(G)` the graph `G - x` is 2-vertex-connected, so deleting the single edge `e` leaves `(G - x) - e = H - x` connected; thus `H` is 2-vertex-connected. By Menger's theorem, `H` contains two vertex-disjoint paths `P_u` (from `u` to `x ∈ V(C)`) and `P_v` (from `v` to `y ∈ V(C)`) with `x != y` and internally disjoint from `C` (possibly of length 0 if `u` or `v` lies on `C`). The vertices `x, y` partition the odd cycle `C` into two internally disjoint arcs `Q_1, Q_2` with `|Q_1| + |Q_2| = |C|` odd, so `|Q_1| != |Q_2| (mod 2)`. Therefore `C_1 = e + P_u + Q_1 + P_v` and `C_2 = e + P_u + Q_2 + P_v` are two simple cycles through `e` of opposite parity; exactly one is even, so `RE(e) >= 1`. QED.

## 4. Sublinear Refutation of Linear Lower Bounds

Because `r(n) = floor(n/6) + 1` and `r_b(n) = floor(n/4) + 1` hold throughout `n = 4..22`, it is natural to ask whether these linear formulas are also lower bounds. Following the classical Bondy–Simonovits [1] iterated 3-sum method (see also [2, 3]), we give a self-contained proof that both linear lower bounds fail on explicit infinite sequences `n_k`.

### Definition (Iterated 3-sum family)
Let `H` be a simple, cubic, 3-vertex-connected, non-Hamiltonian seed graph on `n_0` vertices, and set `t := n_0 - 1`. Fix a vertex `v ∈ V(H)` and form the block `F := H - v` on `t` vertices; the three neighbors `p_1, p_2, p_3` of `v` in `H` are the **ports** of `F` (each of degree 2 in `F`). Define `G_1 := H`. For each `k >= 2`, construct `G_k` from `G_{k-1}` by replacing every vertex `w ∈ V(G_{k-1})` with a disjoint copy `F_w ≅ F` and attaching the three edges incident to `w` in `G_{k-1}` bijectively to the three ports of `F_w` (equivalently, performing `n_{k-1}` sequential vertex 3-sums `M_0 = G_{k-1}`, `M_j = M_{j-1} ⊕_3 H`).

### Lemma R-A (Preservation of 3-connectivity and bipartiteness)
Let `A` and `B` be simple, cubic, 3-vertex-connected graphs with `u ∈ V(A)` (`N_A(u) = {a_1, a_2, a_3}`) and `v ∈ V(B)` (`N_B(v) = {b_1, b_2, b_3}`). The 3-sum `A ⊕_3 B := ((A - u) ⊔ (B - v)) + {a_1 b_1, a_2 b_2, a_3 b_3}` is simple, cubic, and 3-vertex-connected. Moreover, if both `A` and `B` are bipartite, then `A ⊕_3 B` is bipartite.

*Proof.* Since `a_1, a_2, a_3` are distinct in `A` and `b_1, b_2, b_3` are distinct in `B`, adding the three matching edges creates no loops or parallel edges and restores every port degree from 2 to 3. To prove 3-vertex-connectivity, let `S ⊂ V(A ⊕_3 B)` have `|S| = 2`, and set `S_A := S ∩ V(A-u)`, `S_B := S ∩ V(B-v)`.
- **Case 1 (`|S_A| = 2, |S_B| = 0`; symmetrically `0, 2`):** Because `B` is 3-connected, `B - v` is 2-connected (hence connected) and contains all three ports `b_1, b_2, b_3 ∉ S`. Because `A` is 3-connected and `u ∉ S_A`, the graph `A - S_A` is connected, so every vertex `x ∈ V(A - u) \ S_A` has a path to `u` in `A - S_A`. Stopping this path at its first vertex `a_i ∈ {a_1, a_2, a_3} \ S_A` gives a path in `(A - u) - S_A` from `x` to `a_i` (even if `(A - u) - S_A` is disconnected or `S_A ⊂ {a_1, a_2, a_3}`), which connects via `a_i b_i` to the connected subgraph `B - v`. Thus `(A ⊕_3 B) - S` is connected.
- **Case 2 (`|S_A| = 1, |S_B| = 1`):** Since `|S_A ∪ {u}| = 2` and `A` is 3-connected, `(A - u) - S_A` is connected; similarly `(B - v) - S_B` is connected. Among the three vertex-disjoint matching edges `a_1 b_1, a_2 b_2, a_3 b_3`, `S_A` hits at most one `a_i` and `S_B` hits at most one `b_j`, so at least `3 - 1 - 1 = 1` matching edge survives in `(A ⊕_3 B) - S`, joining the two connected sides.
- **Bipartiteness:** If `c_A, c_B : V -> {0, 1}` are proper 2-colorings of `A` and `B`, then `a_1, a_2, a_3` all have color `1 - c_A(u)` and `b_1, b_2, b_3` all have color `1 - c_B(v)`. Flipping the colors on `B - v` if necessary so that `1 - c_B(v) = c_A(u)` ensures that every matching edge `a_i b_i` joins opposite colors while all internal edges remain properly colored.

By induction over the `n_{k-1}` sequential 3-sums, every `G_k` is simple, cubic, 3-vertex-connected, and (when `H` is bipartite) bipartite with color classes of equal size `n_k / 2`. QED.

### Lemma R-B (3-edge cut parity and single port-to-port path reduction)
For every `k >= 2` and every block `F_w ≅ H - v` in `G_k`, the boundary cut `delta_{G_k}(F_w)` consists of exactly 3 edges. For any simple cycle `C` in `G_k`, `|E(C) ∩ delta_{G_k}(F_w)| ∈ {0, 2}`. Consequently, either `C` lies entirely inside a single block `F_w`, or `C` visits at least two blocks; in the latter case, contracting each block `F_w` to `w` sends `C` to a simple cycle `C'` in `G_{k-1}` of length `L' >= 3`, and for every block `F_w` visited by `C`, the intersection `C ∩ F_w` is a **single simple path** between two distinct ports of `F_w`.

*Proof.* Because every vertex of a simple cycle `C` has degree 0 or 2 in `C`, any cut `U ⊂ V(G_k)` satisfies `|E(C) ∩ delta(U)| = sum_{x ∈ U} deg_C(x) - 2|E(C[U])| ≡ 0 (mod 2)`. Since `|delta_{G_k}(F_w)| = 3`, the intersection size is 0 or 2. If `C` is not contained in a single block, every visited block `F_w` has `|E(C) ∩ delta_{G_k}(F_w)| = 2`. Because the three edges of `delta_{G_k}(F_w)` attach bijectively to the three distinct ports of `F_w`, the two cut edges of `C` are incident to two **distinct** ports `q_1 != q_2`. Removing these two cut edges splits `C` into two disjoint simple paths, so by connectedness `C ∩ F_w` is the single simple `q_1`–`q_2` path inside `F_w`. Contracting each `F_w` to `w` therefore yields a closed walk `C'` in `G_{k-1}` with no repeated vertices. Because `G_{k-1}` is simple (Lemma R-A), there is at most one edge between any two distinct blocks `F_{w_1}, F_{w_2}`, ruling out digons (`L' = 2`) and loops (`L' = 1`); hence `L' >= 3` and `C'` is a simple cycle in `G_{k-1}`. QED.

### Lemma R-C (Order, circumference recurrence, and `RE(e)` upper bound)
Let `p_max(H - v)` be the maximum number of **vertices** on a simple path in `H - v` between two distinct ports of `H - v`, and let `c(G)` denote the circumference (maximum simple cycle length) of `G`.
1. Since `H` is cubic and non-Hamiltonian, `p_max(H - v) <= t - 1 = n_0 - 2`: a `t`-vertex path in `H - v` between two ports `a_i, a_j` would close via `v` to a Hamiltonian cycle of `H`.
2. If `H` is also bipartite (`n_0` even), then `t = n_0 - 1` is odd and all three ports of `H - v` lie in the same color class; thus every path between two ports has an even number of edges and an **odd** number of vertices. Combined with `p_max(H - v) <= t - 1` (even), this gives `p_max(H - v) <= t - 2 = n_0 - 3`.
3. For every `k >= 1`, `|V(G_k)| = n_k = n_0 * t^(k-1)` and `c(G_k) <= c(H) * (p_max(H - v))^(k-1)`.
4. For every edge `e ∈ E(G_k)`, `RE(e) <= |C(e) ∩ 2Z| <= floor(c(G_k)/2) - 1`.

*Proof of (3) and (4).* Part (3) holds trivially for `k = 1` (`G_1 = H`). For `k >= 2`, let `C` be any simple cycle in `G_k`:
- *Multi-block case:* By Lemma R-B, `C` contracts to a simple cycle `C'` in `G_{k-1}` of length `L' <= c(G_{k-1})`, using `L'` external matching edges and a single simple path of `p_i <= p_max(H - v)` vertices (`p_i - 1` edges) inside each of the `L'` visited blocks `F_{w_i}`. Summing internal path edges and external matching edges gives:
  `|E(C)| = sum_{i=1}^{L'} (p_i - 1) + L' = sum_{i=1}^{L'} p_i <= L' * p_max(H - v) <= c(G_{k-1}) * p_max(H - v) <= c(H) * (p_max(H - v))^(k-1)`.
- *Single-block case:* If `C` lies inside one block `F_w ≅ H - v`, then since `p_max(H - v) >= 1`, `|C| <= c(H - v) <= c(H) <= c(H) * (p_max(H - v))^(k-1)`.

For (4), every even simple cycle length in a simple graph `G` belongs to `{4, 6, ..., 2 * floor(c(G)/2)}`, a set of cardinality `floor(c(G)/2) - 1` (valid for both even and odd `c(G) >= 3`). Hence `RE(e) <= |C(e) ∩ 2Z| <= floor(c(G_k)/2) - 1`. QED.

### Theorem R1 (Refutation of `r(n) >= floor(n/6) + 1`)
Let `H = P` be the Petersen graph (`IheA@GUAo`, `n_0 = 10`, `t = 9`, cubic, 3-connected, non-Hamiltonian, `c(P) = 9` with witness 9-cycle `[0,1,2,3,4,9,6,8,5]`). Exhaustive DFS over all 10 vertex deletions `P - v` and all 30 port pairs (`verify_r1_r2_seeds.py`) confirms that the exact set of simple port-to-port path edge-lengths is `{3, 4, 6, 7}`, so `p_max(P - v) = 7 + 1 = 8`. By Lemmas R-A/B/C, the iterated 3-sum family `G_k` on `n_k = 10 * 9^(k-1)` vertices satisfies `c(G_k) <= 9 * 8^(k-1)` and:

`r(n_k) <= floor(9 * 8^(k-1) / 2) - 1 = O(n_k^(log_9 8))` (`log_9 8 ≈ 0.94639`).

For every `k >= 10`, `floor(9 * 8^(k-1) / 2) - 1 < floor(n_k / 6) + 1` (proved formally in `Mod8Refutation.lean` as `r1_petersen_refutes_linear`; at `k = 9` the inequality does not yet hold, `r1_petersen_k9_not_yet`). At the first crossing `k = 10` (`n_10 = 3,874,204,890`):

`RE(e) <= 603,979,775 < 645,700,816 = floor(n_10 / 6) + 1`.

### Theorem R2 (Refutation of `r_b(n) >= floor(n/4) + 1`)
Let `H = GK50` be the 50-vertex Georges–Kelmans graph (explicit `graph6` string embedded in `verify_r1_r2_seeds.py`; column-order `edges_sha256 = 8af38363b794fcf5b5ec9fd1322ca81e3c701636d073437bde2253b7c5baf1d7`, lexicographic `sorted(edges)` SHA-256 = `174a6705e780cc593d3f76e50cf540fc76df3acaf7103bea6a46270f6f8d2588`). `verify_r1_r2_seeds.py` independently certifies that `GK50` is simple, cubic, bipartite (`25 + 25`), girth 6, 3-vertex-connected (`0/1225` separating pairs), has all 3 ports of `GK50 - v` in the same color class for all `50/50` vertices `v`, and is **non-Hamiltonian** (exact C++17 cubic unit-propagation backtracking proves 0 Hamiltonian cycles in 2,238 search nodes; sanity-checked on `K_{3,3}`). Hence `n_0 = 50`, `t = 49`, `c(GK50) <= 48`, and `p_max(GK50 - v) <= 47`. By Lemmas R-A/B/C, the bipartite 3-sum family `G_k^{bip}` on `n_k = 50 * 49^(k-1)` vertices satisfies `c(G_k^{bip}) <= 48 * 47^(k-1)` and:

`r_b(n_k) <= 24 * 47^(k-1) - 1 = O(n_k^(log_49 47))` (`log_49 47 ≈ 0.98929`).

For every `k >= 17`, `24 * 47^(k-1) - 1 < floor(n_k / 4) + 1` (proved formally in `Mod8Refutation.lean` as `r2_georges_refutes_bipartite_linear`). At the first crossing `k = 17` (`n_17 = 50 * 49^16`):

`RE(e) <= 13,607,456,939,725,375,373,270,906,903 < 13,805,345,928,049,008,078,816,240,013 = floor(n_17 / 4) + 1`.

## 5. Reproducible `G2` Certificates and Verification Scope

To make the 3-sum bridge between the seed graphs and the infinite families directly inspectable, `generate_g2_certificates.py` deterministically constructs and certifies the second-level 3-sum graphs:
- **R1 `G2` (`n = 90, m = 135`, `r1_g2_n90_certificate.json`):** `edges_sha256 = 86ccb23e2a0e1b2769683aef0cf5ecd3df57d9e8bc75d6b78b035d41c7799930`; verified simple, cubic, connected, `10/10` exact 3-edge-cut blocks, and directly 3-vertex-connected across all 4,005 vertex pairs (`0` separating pairs).
- **R2 `G2` (`n = 2450, m = 3675`, `r2_g2_n2450_certificate.json`):** `edges_sha256 = 76e1072fe69d0203a5c95c7c2f651d913c148b070c1ec56d4e611d6dbb7087ba`, `color_vector_sha256 = 47448f1c46f626b0abdfeff2896fe85b2292d7cf3ba02a7376d9a2b367e76ef2`; verified simple, cubic, connected, bipartite (`1225 + 1225`, `0` monochrome edges), `50/50` blocks with all three ports in the same color class and exact 3-edge boundary cuts, and 3-vertex-connected by Lemma R-A applied to the verified 3-connected seed `GK50`.
- **Lean 4 scope (`Mod8Refutation.lean`):** Pure-Init Lean 4 (0 Mathlib, 0 `sorry`, 12 theorems). Strictly certifies the arithmetic threshold inequalities for R1 (`k >= 10`) and R2 (`k >= 17`), T1 Lemma 1.6, and T3 parity + Bowtie. The 3-sum graph construction, circumference bound, and seed graphs are verified classically (Section 4) and computationally (`verify_r1_r2_seeds.py`, `generate_g2_certificates.py`), not formalized in Lean 4.

## 6. Open Questions

1. **Unboundedness (`r(n) -> infinity` and `r_b(n) -> infinity`):** Theorems R1 and R2 refute only the linear lower bounds `floor(n/6) + 1` and `floor(n/4) + 1`. Whether `r(n) -> infinity` (or `r(n) = Omega(n^beta)` for some `0 < beta <= log_9 8`) remains **open**.
2. **`RE(e) >= 2` for `G != K_4`:** Verified exhaustively for `6 <= n <= 22`, but open in general.
3. **Cycles of length `0 mod 8` (Lyngsie–Merker [5]):** Every 3-connected cubic graph on `n <= 22` vertices has a `0 mod 8` cycle (and for `n ∈ {18, 20, 22}` every edge lies on one), but the general question remains open.

## 7. References

1. J. A. Bondy and M. Simonovits, *Longest Cycles in 3-Connected 3-Regular Graphs*, Canadian Journal of Mathematics **32**(4) (1980), 987–992. [DOI: 10.4153/CJM-1980-076-2](https://doi.org/10.4153/CJM-1980-076-2) | [PDF](https://www.renyi.hu/~miki/BondySimLongest.pdf)
2. Q. Liu, X. Yu, and Z. Zhang, *Circumference of 3-connected cubic graphs*, Journal of Combinatorial Theory, Series B **128** (2018), 134–159. [DOI: 10.1016/j.jctb.2017.08.008](https://doi.org/10.1016/j.jctb.2017.08.008) | [arXiv:1708.08865](https://arxiv.org/abs/1708.08865) (2017).
3. G. Brinkmann, J. Goedgebeur, and B. D. McKay, *The Minimality of the Georges–Kelmans Graph*, Mathematics of Computation **91**(335) (2022), 1483–1500. [DOI: 10.1090/mcom/3701](https://doi.org/10.1090/mcom/3701) | [arXiv:2101.00943](https://arxiv.org/abs/2101.00943) (2021).
4. J. Gao, B. Li, J. Ma, and T. Xie, *On two cycles of consecutive even lengths*, Journal of Graph Theory **106**(2) (2024), 225–238. [DOI: 10.1002/jgt.23074](https://doi.org/10.1002/jgt.23074) | [arXiv:2210.03959](https://arxiv.org/abs/2210.03959) (2022).
5. K. S. Lyngsie and M. Merker, *Cycle lengths modulo $k$ in large 3-connected cubic graphs*, Advances in Combinatorics **2021**:3 (2021), 36 pp. [DOI: 10.19086/aic.18971](https://doi.org/10.19086/aic.18971) | [arXiv:1904.05076](https://arxiv.org/abs/1904.05076) (2019/2021).
6. OEIS Foundation Inc., *Sequence A204198 (Number of (strictly) 3-connected cubic graphs on 2n nodes)*, [https://oeis.org/A204198](https://oeis.org/A204198).

## 8. AI Disclosure

AI language models assisted in literature lookup, certificate search, drafting this manuscript, and writing the Python/C++ verification scripts and Lean 4 arithmetic proofs. All computational certificates and arithmetic theorems were mechanically verified, and the author takes full responsibility for the mathematical claims and accompanying files.
