# Parity-Preserving C-Reducibility for Planar Vizing’s Conjecture ($\Delta = 6$)

Self-contained C++17 certificate generators and independent zero-shared-code verifiers for structural C-reducibility exclusions on minimum counterexamples to Vizing’s Planar Graph Conjecture ($\Delta = 6$).

## Induction Class and Scope of Hypotheses

Throughout this note, let $G$ be a minimum counterexample to $\chi'(G) = 6$ taken over the class of **all simple planar graphs with $\Delta \le 6$** (this ambient induction class is essential, because a reduced graph $G'$ produced by replacing a configuration $C$ with a smaller reducer $C'$ need not remain a $(5,6)$-triangulation or separating-3-cycle-free).

- **Theorem 1** applies to any such minimum counterexample $G$ containing the specific 6-boundary-all-degree-6 configuration `T_tri555_r1` (external boundary degrees `b_ext = (2,3,2,3,2,3)`), **without** requiring $G$ to be free of separating 3-cycles or to be a $(5,6)$-triangulation. Configurations in which one or more of the 6 boundary vertices have degree $\le 5$ are not certified by Theorem 1.
- **Theorems 2–5** apply under the additional hypothesis that $G$ is a **$(5,6)$-triangulation with no separating 3-cycles** (in particular, any fullerene dual).

## Main Results

1. **Lemma 1 (Color-Class Parity Obstruction — theoretical foundation):** For any subgraph $C$ with $\Delta \le 6$ and degree deficit $D(C) = \sum_{v \in V(C)} (6 - d_G(v))$, every realizable boundary coloring $B \in G_0(C)$ satisfies $|V(C)| = 2|E_c(C)| + h_c(B) + m_c$ for each color $c \in \{1,\dots,6\}$, where $m_c$ is the number of vertices of $C$ missing color $c$. Hence $h_c(B) + m_c \equiv |V(C)| \pmod 2$ and $\mathrm{mm}(B) \le \sum_c m_c = D(C)$. Parity-preserving C-reducers ($|V(C')| = |V(C)| - 2k$, $|E(C')| = |E(C)| - 6k$, $D(C') \le D(C)$) map overfull 6-critical graphs to smaller overfull graphs (`full_audit_and_witness.py` `[AUDIT 3]` verifies this concretely on an overfull 6-critical host $H(n=11,m=31) \to H'(n=9,m=25)$).
2. **Lemma 2 (Boundary 5-Vertex Parity Lock — universal proof vs. computational diagnostic):** For general $|V(C)|$ parity, if $D(C) = 2$ and $C$ contains a boundary 5-vertex $v^*$ with external degree $b(v^*) \ge 2$, the lock set $\mathcal{L}(v^*)$ of $\mathrm{mm}(B)=2$ boundary colorings where both parity-mismatched colors appear externally at $v^*$ satisfies $\mathcal{L}(v^*) \cap G_0(C) = \emptyset$ and is invariant under both standard and planar (non-crossing) Kempe closure (see the complete proof below, including both $o \notin B(v^*)$ and $o \in B(v^*)$ subcases). **Scope of the computational step:** `diagnose_d2_1719.cpp` does *not* replace this universal proof; rather, on the concrete instance `T_56_r1 (d2 5-6-5) -> Red1` (`|G0(Cp)| = 27,006`) under standard Kempe closure, it verifies that `G0(C) in L(v6) = 0`, all **1,719 / 1,719** uncertified states lie in $\mathcal{L}(v_6)$, and all **25,287 / 25,287** states outside $\mathcal{L}(v_6)$ close.
3. **Theorem 1 (`T_tri555_r1 -> T_555_wheel`, no separating-3-cycle assumption needed):** For the specific configuration `T_tri555_r1` ($V=9, E=18$) whose 6 boundary vertices all have degree 6 in $G$ (`b_ext = (2,3,2,3,2,3)`), `T_tri555_r1` C-reduces to `T_555_wheel` ($V'=7, E'=12$) without assuming absence of separating 3-cycles: **15,251 / 15,251** states certified (`15,167` $L_0$ + `84` $L_1$, 0 missed; `verify_discoveries.cpp`, `independent_verify.py`, `full_audit_and_witness.py`). Patterns where one or more of the 6 boundary vertices have degree $\le 5$ are outside this certificate.
4. **Theorem 2 & Theorem 3 (Full IPR Reduction):** Under the $(5,6)$-triangulation without separating 3-cycles hypothesis, $G$ contains no adjacent pair of 5-vertices (must satisfy the isolated-pentagon rule, IPR; $n \ge 32$ on fullerene duals). Theorem 2 certifies the base 6-gon case (`T_adj55_r1` $\to$ 6-gon triangulation: **2,945 / 2,945** states, `2,124` $L_0$ + `756` $L_1$ + `65` $L_2$, verified in `verify_discoveries.cpp`, `independent_verify.py`, `full_audit_and_witness.py`). Theorem 3 generalizes this across all **64** boundary-degree assignments in $\{5,6\}^6$: up to the 4-element automorphism group $\mathrm{Aut}(C) \cong \mathbb{Z}_2 \times \mathbb{Z}_2$ of `T_adj55_r1`, the 6-gon triangulation reducer $C'_{24,25,57}$ (equivalently $C'_{24,25,57}$ or its reflection under $\mathrm{Aut}(C)$) certifies all **24 / 24** non-isomorphic boundary-degree patterns: **167,621 / 167,621** states (`165,038` $L_0$ + `2,512` $L_1$ + `71` $L_2$, 0 missed; `export_ipr_24.cpp`, `verify_ipr_24.py`).
5. **Theorem 4 (At Most Two 5-Neighbors per 6-Vertex):** Under the $(5,6)$-triangulation without separating 3-cycles hypothesis, no 6-vertex of $G$ has $\ge 3$ five-neighbors (forcing $n \ge 42$, i.e., $C_{80}$ and above, on fullerene duals). `T_56_r1 (555)` reduces to the 7-gon triangulation `Red1`: **66,559 / 66,559** states (`47,904` $L_0$ + `17,694` $L_1$ [+`3,444` stepping states] + `961` $L_2$, 0 missed; `export_thm4_555.cpp`, `verify_thm4_555.py`).
6. **Theorem 5 (No Distance-2 5–6–5 / Diamond 5–5):** Under the $(5,6)$-triangulation without separating 3-cycles hypothesis, no 6-vertex of $G$ has two 5-neighbors at distance 2 around it (equivalently, no diamond contains two 5-vertices; any two 5-neighbors of a 6-vertex must be strictly opposite). `T_565_d2_3int` ($V=11, E=22, B_v=8$) reduces to `Red_d2_A` ($V'=9, E'=16$, 1 internal vertex, 2 separating-3-cycle-protected chords): **425,093 / 425,093** states (`321,248` $L_0$ + `101,407` $L_1$ + `2,438` $L_2$, 0 missed) on the distinct 8-cycle, plus **4,603 / 4,603** directly at $L_0$ on the sole non-3-cycle boundary coincidence (`e == h`) (`export_thm5_d2.cpp`, `verify_thm5_independent.cpp`, `check_v11_pinched.cpp`, `verify_thm5_d2.py`).

## Proof of Lemma 2 (Boundary 5-Vertex Parity Lock)

Let $C$ be a configuration with $\Delta \le 6$ and degree deficit $D(C) = 2$, and let $v^* \in B(C)$ be a boundary vertex with $d_G(v^*) = 5$ and external degree $b(v^*) \ge 2$. For a boundary 6-edge-coloring $B$, call a color $c \in \{1,\dots,6\}$ *parity-mismatched* if $h_c(B) \not\equiv |V(C)| \pmod 2$ and *parity-matched* if $h_c(B) \equiv |V(C)| \pmod 2$, and let $B(v^*) \subseteq \{1,\dots,6\}$ denote the set of colors appearing on the external half-edges incident to $v^*$. Define
$$\mathcal{L}(v^*) := \bigl\{ B : \mathrm{mm}(B) = 2 \text{ and } \{e_1, e_2\} \subseteq B(v^*) \bigr\},$$
where $e_1, e_2$ are the two parity-mismatched colors of $B$.

- **Disjointness ($\mathcal{L}(v^*) \cap G_0(C) = \emptyset$):** Suppose $B \in G_0(C) \cap \mathcal{L}(v^*)$. By Lemma 1, each color $c$ satisfies $h_c(B) + m_c \equiv |V(C)| \pmod 2$, so the two parity-mismatched colors $e_1, e_2$ must each have $m_{e_i} \ge 1$. Since $\sum_{c=1}^6 m_c = D(C) = 2$, we must have $m_{e_1} = m_{e_2} = 1$ and $m_c = 0$ for all other colors $c$. However, $d_G(v^*) = 5$ forces some color $c^*$ to be missing at $v^*$, hence $c^* \in \{e_1, e_2\}$; this contradicts $\{e_1, e_2\} \subseteq B(v^*)$, because both $e_1$ and $e_2$ already appear on external edges at $v^*$.
- **Kempe invariance (standard and planar/non-crossing):** Let $B \in \mathcal{L}(v^*)$ with parity-mismatched colors $e_1, e_2$ and parity-matched colors $o_1, o_2, o_3, o_4$. For any chosen color pair $\{\alpha, \beta\}$, let $S = B_\alpha \triangle B_\beta$ be the set of boundary vertices incident to an external edge of exactly one of $\alpha, \beta$; note that $|S| \equiv h_\alpha(B) + h_\beta(B) \pmod 2$.
  1. **Case $\{\alpha, \beta\} = \{e_1, e_2\}$:** $|S| \equiv (|V(C)|+1)+(|V(C)|+1) \equiv 0 \pmod 2$ is even, and $\{e_1, e_2\} \subseteq B(v^*)$ gives $v^* \notin S$. The adversary pairs all of $S$ into a non-crossing perfect matching; swapping any subset of pairs preserves the parities of $h_{e_1}, h_{e_2}$ and leaves $B(v^*)$ unchanged, so $B' \in \mathcal{L}(v^*)$.
  2. **Case $\{\alpha, \beta\} = \{o_1, o_2\}$:** $|S| \equiv |V(C)| + |V(C)| \equiv 0 \pmod 2$ is even. The adversary pairs all of $S$ into a non-crossing perfect matching; swapping any subset of pairs preserves all color-class parities and does not touch $e_1, e_2 \in B(v^*)$, so $B' \in \mathcal{L}(v^*)$.
  3. **Case $\{\alpha, \beta\} = \{e_1, o\}$** (and symmetrically $\{e_2, o\}$): $|S| \equiv (|V(C)|+1) + |V(C)| \equiv 1 \pmod 2$ is odd (so $S \neq \emptyset$). There are two subcases:
     - *Subcase 3(i): $o \notin B(v^*)$.* Then $v^* \in S$. The adversary leaves $v^*$ as the unique singleton and pairs $S \setminus \{v^*\}$ into a non-crossing perfect matching. If $\{v^*\}$ is not swapped, all parities and $\{e_1, e_2\} \subseteq B(v^*)$ remain unchanged; if $\{v^*\}$ is swapped, $h_{e_1}$ and $h_o$ flip parity (making $\{o, e_2\}$ the new parity-mismatched pair) while $e_1$ at $v^*$ becomes $o$, so $\{o, e_2\} \subseteq B'(v^*)$ and $B' \in \mathcal{L}(v^*)$.
     - *Subcase 3(ii): $o \in B(v^*)$* (which occurs whenever $b(v^*) \ge 3$ and $o$ is among the external colors at $v^*$). Then both $e_1, o \in B(v^*)$, so $v^* \notin S$. Because $|S|$ is odd, the adversary picks an arbitrary vertex $w \in S$ as the unique singleton and pairs $S \setminus \{w\}$ into a non-crossing perfect matching. Since $v^* \notin S$, $B'(v^*) = B(v^*)$ is unchanged and already contains $\{e_1, e_2, o\}$. Whether $\{w\}$ is swapped (shifting the parity-mismatched pair to $\{o, e_2\}$) or not (keeping $\{e_1, e_2\}$), the resulting parity-mismatched pair stays inside $B'(v^*)$, so $B' \in \mathcal{L}(v^*)$.

Since the adversary always uses a non-crossing (planar) partial matching of $S$, $\mathcal{L}(v^*)$ is closed under both planar and standard Kempe closure. $\square$

## Glossary of Configurations and Notation

| Symbol / Name | Meaning for External Readers |
|---|---|
| `G0(C)` | Set of realizable boundary 6-edge-colorings of configuration $C$ (restrictions to the external half-edges of proper 6-edge-colorings of $C$). |
| `h_c(B)` | Number of external half-edges colored $c \in \{1,\dots,6\}$ in boundary coloring $B$. |
| `D(C)` | Degree deficit $\sum_{v \in V(C)} (6 - d_G(v))$, equal to the total number of missing color slots inside $C$ in any 6-edge-coloring. |
| `mm(B)` | Number of parity-mismatched colors $c$ with $h_c(B) \not\equiv |V(C)| \pmod 2$. |
| `L(v*)` | Boundary 5-vertex parity lock set $\mathcal{L}(v^*)$: boundary colorings with $\mathrm{mm}(B) = 2$ whose two parity-mismatched colors both appear externally at boundary 5-vertex $v^*$. |
| `L0 / L1 / L2` | Kempe-closure levels: $L_0$ = directly in $G_0(C)$; $L_1$ = reaches $L_0$ in 1 adversarial Kempe move; $L_2$ = reaches $L_0 \cup L_1$ in 1 adversarial Kempe move (2 moves total). |
| `T_tri555_r1` | 9-vertex, 18-edge configuration consisting of a triangle of three 5-vertices surrounded by a 6-cycle of six degree-6 boundary vertices (`b_ext = (2,3,2,3,2,3)`). |
| `T_555_wheel` | 7-vertex, 12-edge parity-preserving C-reducer for `T_tri555_r1` (a 6-wheel replacing the interior 5-5-5 triangle). |
| `T_adj55_r1` | 8-vertex configuration of two adjacent internal 5-vertices surrounded by a 6-cycle boundary (64 boundary-degree assignments in $\{5,6\}^6$, 24 orbits under $\mathrm{Aut}(C) \cong \mathbb{Z}_2 \times \mathbb{Z}_2$). |
| `C'_{24,25,57}` | 6-gon triangulation reducer (chords `2-4`, `2-5`, `5-7` on the 6-cycle) certifying Theorems 2 and 3. |
| `T_56_r1 (555)` | 9-vertex configuration of a central 6-vertex with three non-adjacent 5-neighbors (Theorem 4). |
| `T_56_r1 (d2 5-6-5)` | 9-vertex patch of a 6-vertex with two 5-neighbors at distance 2 around it and $D(C)=2$, used in the Lemma 2 diagnostic (`diagnose_d2_1719.cpp`). |
| `Red1` | 7-gon triangulation reducer (4 separating-3-cycle-protected chords) used in Theorem 4 and the Lemma 2 diagnostic. |
| `T_565_d2_3int` | 11-vertex, 22-edge, 8-boundary-vertex configuration with 3 internal vertices certifying absence of distance-2 `5-6-5` / diamond `5-5` (Theorem 5). |
| `Red_d2_A` | 9-vertex, 16-edge parity-preserving C-reducer for `T_565_d2_3int` (1 internal vertex, 2 separating-3-cycle-protected chords). |
| `e == h` | The unique boundary-vertex coincidence on the 8-cycle of `T_565_d2_3int` not excluded by simplicity, $\Delta \le 6$, or absence of separating 3-cycles; certified separately in `check_v11_pinched.cpp` (`4,603/4,603` at $L_0$). |
| `opp 5-6-5` / `T_565_wheel` | Configuration of a 6-vertex with two strictly opposite 5-neighbors; remains **open** and is not ruled out by this archive. |

## Scope Boundaries and Open Problems

- **Not a full proof of Planar Vizing’s Conjecture ($\Delta = 6$):** This archive establishes structural C-reducibility exclusions on minimum counterexamples, not a complete discharging or full proof of the conjecture.
- **Open `opp 5-6-5` configuration:** Among $(5,6)$-triangulations without separating 3-cycles, the opposite 5–6–5 configuration (`T_565_wheel` / `opp 5-6-5`) remains **open** and is not ruled out by the scripts in this archive.
- **Separating 3-cycles & Theorem 1 boundary degrees:** Theorems 2–5 assume the absence of separating 3-cycles (which holds for all fullerene duals); planar graphs containing separating 3-cycles are outside their scope. Theorem 1 requires no separating-3-cycle assumption, but is certified only when all 6 boundary vertices of `T_tri555_r1` have degree 6 in $G$.
- **No $r \ge 2$ exhaustive Kempe scan:** This package focuses exclusively on parity-preserving C-reducibility; no exhaustive $r \ge 2$ Kempe search is claimed.

## One-Command Reproduction

Requires `g++` (C++17) and `python3` (standard library only). The full suite compiles all C++17 generators/verifiers, exports certificates, and runs all independent zero-shared-code verifiers in approximately **3–18 minutes** on a single CPU core (measured ~170–1,078 seconds end-to-end on a shared Linux VM depending on hardware and concurrent CPU load):

```bash
bash run_all.sh
```

Verify file integrity before running:

```bash
sha256sum -c SHA256SUMS.txt
```

## Package Contents

- `run_all.sh` — Single-command end-to-end build and verification script.
- `verify_discoveries.cpp`, `independent_verify.py`, `full_audit_and_witness.py` — Theorem 1 & Theorem 2 certificate generation, independent verification, and overfull host preservation audit.
- `export_ipr_24.cpp`, `verify_ipr_24.py` — Theorem 3 (24/24 IPR boundary-degree patterns up to $\mathrm{Aut}(C)$).
- `export_thm4_555.cpp`, `verify_thm4_555.py` — Theorem 4 (3-five-neighbor exclusion).
- `diagnose_d2_1719.cpp` — Lemma 2 standard-Kempe diagnostic verification (`|G0(Cp)| = 27,006`, `1,719/1,719` missed in $\mathcal{L}(v_6)$, `25,287/25,287` outside $\mathcal{L}(v_6)$ closed).
- `export_thm5_d2.cpp`, `verify_thm5_independent.cpp`, `check_v11_pinched.cpp`, `verify_thm5_d2.py` — Theorem 5 certificate generation, 100% independent C++17 verification, `e == h` boundary coincidence check, and pure Python cross-audit.
- `zenodo_metadata.json` — Zenodo v1.0.0 release metadata.
- `SHA256SUMS.txt` — Cryptographic manifest for all package files.

## License, Authorship, and AI Usage Disclosure

- **License:** Creative Commons Attribution 4.0 International (CC-BY-4.0).
- **Author:** Alp Albayrak (Independent Researcher, Istanbul, Türkiye; ORCID: `0009-0008-9737-4477`).
- **AI Usage Disclosure:** AI models assisted in drafting the C++17 certificate generators, independent Python/C++17 verifiers, and documentation, as well as running automated verification checks. Alp Albayrak directed the research scope, defined the verification standards, and takes sole responsibility for this record. All reported computational counts are deterministically checked by the included zero-shared-code verifiers. This technical note and software package has not undergone external journal peer review.
