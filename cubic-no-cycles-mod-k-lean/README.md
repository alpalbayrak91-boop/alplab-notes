# Arbitrarily Large 2-Connected Cubic Graphs Without Cycles of Length Divisible by k (k >= 5): Pure-Init Lean 4 Formalization

This archive provides a **Mathlib-free, Pure-Init Lean 4** formalization (`leanprover/lean4:v4.37.0-rc1`, 29 modules, 7,447 lines of Lean 4, zero external dependencies) and a zero-dependency **Python brute-force verification twin** (`verify_chains_30.py`, 30 explicit graphs) proving the complete `m = 0` avoidance direction of the closing question of Lyngsie and Merker (*Advances in Combinatorics* 2021:3, Section 6):

> **Theorem (`KolL.SomutM0` / `KolL.kilit_SomutM0`):** For every integer `k >= 5` and every natural number `N`, there exists a finite simple, cubic (3-regular), 2-vertex-connected graph `G` on at least `N + 8` vertices such that no simple cycle in `G` has length divisible by `k`.

Combined with the classical positive results for `k <= 4` — every 2-connected cubic graph has an even cycle (`k in {1, 2}`), a cycle of length `0 (mod 3)` (Chen and Saito, *J. Combin. Theory Ser. B* 60(2) (1994), 277–292), and a cycle of length `0 (mod 4)` (Dean, Lesniak, and Saito, *Discrete Mathematics* 121 (1993), 37–49) — the statement *"every sufficiently large 2-connected cubic simple graph contains a cycle of length divisible by k"* holds **if and only if `k in {1, 2, 3, 4}`**.

## 1. Main Lean 4 Statement (`KolL/SomutIfade.lean` and `KolL/CizgeTanim.lean`)

The exported theorem statements `Hedef_SomutM0` and `Hedef_SomutM0_N` make **no reference** to chain abstractions, 2-poles, atoms, or formula predicates; they quantify directly over elementary finite graphs on `{0, ..., G.n - 1}`:

```lean
structure Cizge where
  n : Nat
  adj : Nat → Nat → Bool

def Basit (G : Cizge) : Prop :=
  (∀ u : Nat, G.adj u u = false) ∧
  (∀ u v : Nat, G.adj u v = G.adj v u) ∧
  (∀ u v : Nat, G.adj u v = true → u < G.n ∧ v < G.n)

def komsuSay (adj : Nat → Nat → Bool) (u : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => (if adj u m then 1 else 0) + komsuSay adj u m

def derece (G : Cizge) (u : Nat) : Nat := komsuSay G.adj u G.n

def Kubik (G : Cizge) : Prop :=
  ∀ u : Nat, u < G.n → derece G u = 3

def ZincirKomsu (G : Cizge) : List Nat → Prop
  | [] => True
  | [_] => True
  | u :: v :: rest => G.adj u v = true ∧ ZincirKomsu G (v :: rest)

def BasitYol (G : Cizge) (x y : Nat) (vs : List Nat) : Prop :=
  vs ≠ [] ∧ vs.head? = some x ∧ vs.getLast? = some y ∧ vs.Nodup ∧
  (∀ u : Nat, u ∈ vs → u < G.n) ∧ ZincirKomsu G vs

def BasitCevrim (G : Cizge) (vs : List Nat) : Prop :=
  ∃ (u v w : Nat) (rest : List Nat),
    vs = u :: v :: w :: rest ∧ vs.Nodup ∧ (∀ z : Nat, z ∈ vs → z < G.n) ∧
    ZincirKomsu G vs ∧ G.adj ((v :: w :: rest).getLast (by simp)) u = true

def IkiBaglantili (G : Cizge) : Prop :=
  3 ≤ G.n ∧ ∀ z a b : Nat, a < G.n → b < G.n → a ≠ z → b ≠ z →
    ∃ vs : List Nat, BasitYol G a b vs ∧ z ∉ vs

def Hedef_SomutM0 : Prop :=
  ∀ k N : Nat, 5 ≤ k →
    ∃ G : Cizge,
      Basit G ∧ Kubik G ∧ IkiBaglantili G ∧ N + 8 ≤ G.n ∧
      ∀ l : Nat, (∃ vs : List Nat, BasitCevrim G vs ∧ vs.length = l) → l % k ≠ 0

def Hedef_SomutM0_N : Prop :=
  ∀ k N : Nat, 5 ≤ k →
    ∃ G : Cizge,
      Basit G ∧ Kubik G ∧ IkiBaglantili G ∧ N ≤ G.n ∧
      ∀ vs : List Nat, BasitCevrim G vs → vs.length % k ≠ 0
```

To guard against predicate vacuity or specification defects, `KolL/KalibrasyonK4.lean` additionally proves inside Lean 4 that the complete graph `K_4` satisfies `Basit k4`, `Kubik k4`, and `IkiBaglantili k4`, admits `BasitCevrim` witnesses of lengths `3` and `4` (confirming `K_4` cannot avoid `k = 3` or `k = 4`), and admits no `BasitCevrim` of length `5`.

## 2. Proof Architecture and Complete File Manifest

The formalization is organized into four layers:
1. **Layer I — Arithmetic cycle-spectrum families (`T31..T38`, `T32`, `K9`, `K10`, `M0`):** Closed-form modular avoidance over the 7-branch chain cycle-length predicate `KolL.Uzunluk S1 S2 d l` for `4 | k` (`T31`, `T32`: Kollár–Sarnak / X-ladder family `D (x) Q^n (x) D`), `k == 3 (mod 4)` (`T33`), `k == 2 (mod 4), k >= 14` (`T34`), `k == 1 (mod 4), k >= 13` (`T35`), `k = 6` and `k = 5` fat-rung chains (`T37`, `T38`), `k = 9` and `k = 10` custom 2-pole cap families (`K9`, `K10`), and the unified `k >= 5` combiner `M0`.
2. **Layer II — Concrete graph realization and general Proposition 2.1' equivalence (`LA05a`, `LA05b`, `LA05c`):** Explicit adjacency construction `zincirKur` (`LA05a`: simplicity, 3-regularity, vertex lower bound `|V| >= genislik d + 8` including empty-word `d = []` direct cap stitching), inductive 2-edge-cut path/cycle decomposition and 6 finite base-cap certificates without `native_decide` (`LA05b`, 3,712 lines), and two-way equivalence between inductive 2-pole folding `KatlaUzunluk` and the 7-branch formula `KolL.Uzunluk` (`LA05c`).
3. **Layer III — End-to-end concrete counterexample (`SomutIfade`, `SomutM0`, `KilitSomutM0`):** Combines `M0 + LA05a + LA05b + LA05c` to establish `KolL.kilit_SomutM0` and `KolL.kilit_SomutM0_N` (`3,853` exported kernel declarations).
4. **Layer IV — Calibration and brute-force twin (`KalibrasyonK4.lean`, `verify_chains_30.py`):** Formal `K_4` non-vacuity calibration in Lean 4 plus independent brute-force DFS cycle enumeration across 30 explicit 2-connected cubic graphs (`8 <= |V| <= 58`, up to `11,472` simple cycles per graph) with zero discrepancies.

| Relative Path | Lines | Role | SHA-256 |
|---|---:|---|---|
| `KolL/Tanim.lean` | 58 | Abstract `Atom` (`Q`, `R`, `F`), `Kapak`, and 7-branch `Uzunluk` predicate | `9e522872b6e7bbaafe52ff8929b080275488f059155774f1348abdda4d115491` |
| `KolL/Ifade.lean` | 43 | Locked statements `Hedef_T31`, `Hedef_T33`, `Hedef_T34`, `Hedef_T35`, `Hedef_T37`, `Hedef_T38` | `535fde6e96e45886d22894172cfc6de06051b1a8b092e2629b8440539322a707` |
| `KolL/T31.lean` | 169 | Exact spectrum `{3, 4, 4n+8} U {4j+2, 4j+3}` for `D (x) Q^n (x) D` | `f8ab42cd3faf852bb0287f7eacbbfb840124e7071b1216a285465bc978255876` |
| `KolL/T33.lean` | 346 | Avoidance for `k = 4q + 3 >= 7` | `dd633920d944ffb1b074060443ec19d2d9973061fe0f0c0d0d17ac35e70cd20e` |
| `KolL/T34.lean` | 319 | Avoidance for `k = 4a + 2 >= 14` | `13b30926bc7f4a4c74c86a3eb63f0615c7d04faf73bffbfe3463f092f91c3923` |
| `KolL/T35.lean` | 458 | Avoidance for `k = 4q + 1 >= 13` | `59028e83f3d291384d84ebc6fe71022b4f9fcece4a21106755cc7e3001ee9892` |
| `KolL/T37.lean` | 147 | Fat-rung avoidance for `k = 6` (`H_1 (x) (Q F(D))^s (x) D`) | `0195e76093b002b2fee109ac47659c4a73cc2c33fc19f991dcb488aee221ba47` |
| `KolL/T38.lean` | 169 | Fat-rung avoidance for `k = 5` (`D (x) (Q F(S_8) Q)^s (x) D`) | `8a18221c0aab6ae002cb645e51dce9360807a77075e5551443e77d983c1a09d9` |
| `KolL/Ifade2.lean` | 38 | Locked statements `Hedef_T32`, `Hedef_K9`, `Hedef_K10`, `Hedef_M0` and `Izinli` | `0db22a09b65c20c476b58f86346301053046f7181c8866cf19e8efba099ee9c2` |
| `KolL/T32.lean` | 42 | Avoidance for `k = 4h >= 8` via `T31` | `2e2eb7c6ceab4f11aa97421b51d13202505b513180d13ae5bf417bba87e6b9b4` |
| `KolL/K9.lean` | 244 | Avoidance for `k = 9` (`kap9a` / `kap9b` alternating `R/Q` chain) | `309a734087419412b6cdda213529486f4a60a8544f44fe2e254b315e38a1ff14` |
| `KolL/K10.lean` | 197 | Avoidance for `k = 10` (`elmas` / `kap10` `(R Q Q)^s R` chain) | `9cad8239daa1551214db9c0b2f20f21e00151e2d81766609646143b9710cf8a3` |
| `KolL/M0.lean` | 240 | Unified arithmetic theorem `KolL.M0 : Hedef_M0` for all `k >= 5` | `e5c7790407e60133b7838459db9eb43c87f3afd07ba006723a9bba412b345389` |
| `KolL/KilitT32.lean` | 4 | Signature lock `KolL.kilit_T32` | `28d55d619aceca2d5849b24939ce9e3205836d1804f511c09ad5efe9e9e86252` |
| `KolL/KilitK9.lean` | 4 | Signature lock `KolL.kilit_K9` | `755375c704b9ffe76aea0a96c3c90ce1364fd20f33fa4353aa9c3716d8f642ae` |
| `KolL/KilitK10.lean` | 4 | Signature lock `KolL.kilit_K10` | `25ee73feb26f7dea3021f00ca66a39aef07f31ef71f9c3a9214ec8d10929f6d6` |
| `KolL/KilitM0.lean` | 4 | Signature lock `KolL.kilit_M0` | `14c917a9f0ea55caca67706f0a1ac67d042bd7d4874e6f4401e737c10b0e00d6` |
| `KolL/CizgeTanim.lean` | 212 | Elementary finite graph definitions, 6 concrete base caps, `zincirKur` | `2ce1c9d55edff0390742cb607a7092b1df6a2367b559a0d519d31f6db34c1e73` |
| `KolL/CizgeIfade.lean` | 60 | Locked statements `Hedef_LA05a`, `Hedef_LA05b`, `Hedef_LA05c` | `b3e5c689a7e806ac81b9ea59eca70a906b5b2835820d6c4671a0793e215f6e27` |
| `KolL/LA05a.lean` | 551 | Concrete graph builder validity, simplicity, 3-regularity, vertex bound | `5f7dee0b3de0e92511a63b493f679e8a05019212266c872fc772cd5b35fcbdf8` |
| `KolL/LA05b.lean` | 3712 | 2-edge-cut path/cycle decomposition, 2-connectivity, 6 base-cap spectra | `42a31a296de5a9e97785e6912f191d019901798be4d33296e814ef6a14742a48` |
| `KolL/LA05c.lean` | 264 | Folding-to-formula equivalence (`KatlaUzunluk <-> Uzunluk`) & bridge | `f28f086b8ea99c44811a4c7f0c1ee732cf814be948280472089cdf7b09fd0c6d` |
| `KolL/KilitLA05a.lean` | 4 | Signature lock `KolL.kilit_LA05a` | `65c9b828cb46966f013b766634724914f353ff690cc051d7aa66879d21acf816` |
| `KolL/KilitLA05b.lean` | 4 | Signature lock `KolL.kilit_LA05b` | `1a73948764325ce96cfc27facbec120df01374cf0b902a73d623a8b175749061` |
| `KolL/KilitLA05c.lean` | 4 | Signature lock `KolL.kilit_LA05c` | `4b75e5eaddafca44dd5633c5899d9fae95f26eb0ae2043ea2e8d08e2227a423f` |
| `KolL/SomutIfade.lean` | 27 | Concrete graph statements `Hedef_SomutM0` and `Hedef_SomutM0_N` | `812edff20f3f3123e2fb9ca8d62a83c9f8b9d6ca03e9618a2a635ba4749fa012` |
| `KolL/SomutM0.lean` | 28 | End-to-end proofs `KolL.SomutM0` and `KolL.SomutM0_N` | `78d190ee2616b870a4f79400ac0e8e9d8aad3c1bcd9dc7cd0febbc72eacabede` |
| `KolL/KilitSomutM0.lean` | 5 | Signature locks `KolL.kilit_SomutM0` and `KolL.kilit_SomutM0_N` | `fd79240f3d7832bab3c32424624c6e66331e7a71f4419a114d7c45d76b43b9db` |
| `KolL/KalibrasyonK4.lean` | 90 | `K_4` non-vacuity and positive/negative cycle-detection calibration | `b120549e817713d5ad27e0339eb3fa0872e81a98e87107854f1c692b3b5fcfbf` |
| `verify_chains_30.py` | 349 | Zero-dependency Python brute-force checker across 30 explicit cubic graphs | `b11b89ca1dd7fdac61c3fb7ac8795cdba0c1fac22f7378a157e782d55bf3bef7` |
| `verify.sh` | 118 | One-command clean-room verification and fail-closed axiom audit script | `23ca03d6e23db6d222c475792d827db3468ce955c77109185d41ef835177a7fd` |
| `lean-toolchain` | 1 | Pinned Lean 4 version (`leanprover/lean4:v4.37.0-rc1`) | `f11739c25d1640e2b3fda8a98af6d64e97d7b2b1c99840535587a9079b3afee7` |
| `LICENSE` | 24 | CC-BY-4.0 (documentation) and MIT (Lean 4 / Python code) | `f5c43bc597851ae57dfad675bea2a14c0293fef44664af8cc826de024718f6d2` |
| `lean_gate_somut_m0_stdout.txt` | 64 | Clean-room 6-kernel compilation and replay receipt (gate passed; Turkish console receipt, 3,853 decls) | `9999ea5a222491f09b109e109df7698032e65fcaf876dcb11d6c9ed920ceb540` |
| `zenodo_metadata.json` | — | Zenodo record metadata | see `SHA256SUMS.txt` |
| `SHA256SUMS.txt` | — | Cryptographic SHA-256 manifest for all archive files | — |

## 3. Verification Commands and Multi-Kernel Audit

Requirements: `lean` (`leanprover/lean4:v4.37.0-rc1`), `python3` (standard library only), `sha256sum`, `awk`. **No Mathlib, no Lake download, and no internet connection are required.**

```bash
# One-command full verification (~35-50 seconds):
#   1. Verifies all file SHA-256 checksums
#   2. Runs brute-force DFS cycle checks on 30 explicit cubic graphs
#   3. Compiles all 29 Pure-Init Lean 4 modules from scratch in a clean temp directory
#   4. Enforces fail-closed axiom whitelist ([propext, Classical.choice, Quot.sound] only)
./verify.sh

# Optional: full 6-kernel replay when leanexport and lake check are installed (~90 seconds):
./verify.sh --multi-kernel
```

`KolL.kilit_SomutM0` and `KolL.kilit_SomutM0_N` (`3,853` exported kernel declarations, `705,826` export lines from `Init`) have been replayed and accepted by **all six independent Lean 4 kernel checkers**:
- `Lean default` (`accepted`)
- `Lean paranoid` (`accepted`)
- `lean4lean` (`checked 3850 declarations`, `accepted`)
- `nanoda` (`accepted`)
- `con-leche` (`accepted 3853 declarations (--verified)`)
- `con-ron` (`accepted 3853 declarations (--verified)`)

All exported theorems use strictly the three standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, `admit`, `native_decide`, `ofReduceBool`, `trustCompiler`, custom axioms, or metaprogramming.

## 4. Literature Attribution

- **Lyngsie and Merker (2021):** Kasper Szabo Lyngsie and Martin Merker, *"Cycle lengths modulo k in large 3-connected cubic graphs"*, *Advances in Combinatorics* 2021:3 (DOI: [10.19086/aic.18971](https://doi.org/10.19086/aic.18971), arXiv:[1904.05076](https://arxiv.org/abs/1904.05076)), introduced the *cross-ladder* construction (Definition 6.1), proved avoidance for `3 | m`, `3 | k`, `k >= 12` (Theorem 6.4), and asked at the end of Section 6 for which pairs `(m, k)` every sufficiently large 2-connected cubic graph contains a cycle of length `m (mod k)`.
- **Known base graph families and related cycle-spectrum constructions:** In Guo and Royle (*J. Combin. Theory Ser. B* 176 (2026), 561–583, arXiv:[2409.02678](https://arxiv.org/abs/2409.02678), Section 2.1), the Kollár–Sarnak graphs are denoted `KS(k)` on `4k` vertices; under our re-indexing `k = n + 2`, the `4 | k` subfamily `G_n = D (x) Q^n (x) D` on `4n + 8` vertices (`KolL/T31.lean`, `KolL/T32.lean`) corresponds to `KS(n + 2)` (also realized as connectivity-2 `(3,6)`-fullerenes). Related modular cycle-length gaps in circular cross-ladder closures appear in Goedgebeur, Jooken, Provoost, and Zamfirescu (*"On a conjecture of Faudree and Schelp"*, arXiv:[2506.09667](https://arxiv.org/abs/2506.09667), Theorem 2), who construct for every `k >= 2` a `6k`-vertex cubic Hamiltonian-connected graph whose cycle-length spectrum is `{4} U {3m + 2 : 1 <= m <= k - 1} U [3k, 6k]`. Those base families and cross-ladder building blocks are **not** claimed as new graph constructions; the contribution formalized here is the complete `m = 0` avoidance classification across **all** moduli `k >= 5` (including odd moduli, `k in {5, 6}` via fat-rung chains, and `k in {9, 10}` via 10-, 12-, and 14-vertex 2-pole caps) together with its end-to-end machine-checked proof.
- **Prior Zenodo record in this research line:** Related subcubic `(0 mod 4)`-cycle avoidance results by the author appear on Zenodo at DOI [10.5281/zenodo.25422221](https://doi.org/10.5281/zenodo.25422221).

## 5. Explicit Scope Boundaries and Limitations

1. **Strictly `m = 0` (`k >= 5` avoidance direction):** This formalization covers **only** the divisible-length slice `m = 0` for `k >= 5` (`l % k != 0`).
2. **`k <= 4` necessity direction is external published literature:** The positive direction for `k in {1, 2, 3, 4}` (Chen and Saito 1994 for `k = 3`; Dean, Lesniak, and Saito 1993 for `k = 4`; bipartiteness/even-cycle existence for `k in {1, 2}`) is **not** formalized in Lean 4 in this archive.
3. **Non-zero residues (`m >= 1`) and conditional necessity theorems are separate:** Avoidance constructions for `m != 0 (mod k)` and structural necessity theorems for `k >= 5, m != 0` (such as forcing `m in {1, 2, 3, 4}` for `k = 5` or `m in {2, 4, 5, 6}` for `k = 7`, which rely on a separate two-disjoint-edge cycle theorem in 3-connected cubic graphs) are **not** part of this archive.
4. **Elementary `KolL.Cizge` representation vs. Mathlib `SimpleGraph`:** To enable fast, self-contained replay across all six independent Lean 4 kernel checkers without a multi-gigabyte Mathlib dependency, graphs are represented directly on `{0, ..., n - 1}` in `KolL/CizgeTanim.lean`. While `KolL/KalibrasyonK4.lean` mechanically verifies non-vacuity and positive/negative cycle detection on `K_4`, a formal equivalence bridge to Mathlib's `SimpleGraph.Walk.IsCycle` is not included.
5. **No human expert peer review yet:** This technical note and formalization have not yet been reviewed by an external human graph-theory referee.

## 6. Authorship, License, and AI Assistance Disclosure

- **Author:** Alp Albayrak (Independent Researcher, Istanbul, Türkiye; ORCID: `0009-0008-9737-4477`).
- **License:** Documentation under CC-BY-4.0; Lean 4 and Python source code under the MIT License (see `LICENSE`).
- **AI Assistance Disclosure:** AI reasoning and coding models assisted in drafting the Lean 4 proofs, the Python verification twin, and this documentation, as well as executing automated multi-kernel compilation and audit checks. Alp Albayrak directed the research program, established the verification and scope-disclosure standards, and takes sole responsibility for this record.
- **Zenodo Terms of Use v1.3 and Record Positioning:** Uploaded strictly for open, non-military scientific research purposes in compliance with Zenodo Terms of Use v1.3. To avoid record fragmentation, this archive is linked via `isSupplementTo` to the author's prior subcubic cycle-length record ([10.5281/zenodo.25422221](https://doi.org/10.5281/zenodo.25422221)) while providing a standalone, self-contained Pure-Init Lean 4 proof artifact for the complete 2-connected cubic `m = 0` (`k >= 5`) avoidance slice.
