# Divisive Normalization-Thompson Bridge: Contraction Laws, $p > 1$ Bifurcation Counterexamples, and Formal Verification

> **English Translation Note:** This is a complete English translation of the archived Turkish technical note [`zenodo/divnorm_thompson_technical_note.md`](zenodo/divnorm_thompson_technical_note.md) from Zenodo record `10.5281/zenodo.25620654`, preserved byte-for-byte in `./zenodo/`.

**Sensory Neuroscience (Carandini-Heeger Iterative Divisive Normalization) $\longleftrightarrow$ Cone Metric Geometry (Thompson Part Metric and Boundary-Fixed Sinkhorn Scaling)**

- **Author:** Alp Albayrak (Independent Researcher, Istanbul, Turkiye; ORCID: `0009-0008-9737-4477`)
- **Version and Date:** v1.0.0 · 25 December 2026 (final revised text incorporating pre-release mathematical review fixes)
- **Original Archive License:** CC-BY-4.0 (`zenodo/LICENSE`; code/Lean formalizations dual-licensed MIT in this repository)
- **Archive Components (`./zenodo/`):**
  1. `divnorm_thompson_core.lean` (795 lines, 12 theorems, pure Lean 4 Core, 0 Mathlib)
  2. `divnorm_real_banach.lean` (661 lines, 5 theorems, `Mathlib.Analysis.SpecialFunctions.Pow.Real`)
  3. `divnorm_p_gt_1_spectral.lean` (1163 lines, 9 theorems, `Pow.Deriv` + `Trigonometric.Deriv`)
  4. `SIRA.txt` and `ANA_TEOREMLER.txt` (3-file compilation order, 26 main theorems)
  5. `lean_gate_stdout.txt` (verification output from 6 independent Lean 4 kernels; toolchain `leanprover/lean4:v4.37.0-rc1`, axioms strictly `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`)
  6. `divnorm_thompson_repro.py` and `python_repro_stdout.txt` (6-task pure Python standard-library reproduction script, 40/40 exact line match)
  7. `independent_review_report.md` (pre-revision mathematical review report on the initial draft; English translation: `independent_review_report_en.md`)

## 1. Is the Connection Real or Merely an Analogy? (Definitional Structural Bridge)

In sensory neuroscience, the Carandini-Heeger (Heeger 1992; Carandini & Heeger 2012) iterative divisive normalization operator on the open positive cone $\mathbb{R}_{>0}^n$ (or over any linearly ordered field $K$) is defined by
$$F_i(x) = \frac{b_i}{\sigma_i + \sum_{j=1}^n V_{ij} x_j^p}, \qquad b_i > 0,\; \sigma_i \ge 0,\; V_{ij} \ge 0,\; p > 0$$
where $b_i$ denotes feedforward excitatory drive, $\sigma_i$ the semi-saturation constant, $V_{ij}$ the lateral divisive suppression matrix, and $p$ the contrast-energy exponent (typically $p \approx 2$ in biology).

The connection of this operator to **Cone Metric Geometry** (the Thompson part metric $d_T(x,y)=\max_i |\ln(x_i/y_i)|$ and antitone / order-reversing cone operators) and **Matrix Scaling** (Brualdi-Parter-Schneider 1966; Sinkhorn-Knopp 1967) is not a loose analogy, but a three-level exact algebraic identity:

| Regime | Exact Mathematical Identity | Difference from Standard Balanced Sinkhorn |
| :--- | :--- | :--- |
| $\sigma = 0,\; p = 1$ | **Exact identity:** $F_i(x) = b_i / (Vx)_i$ is directly a symmetric/bipartite Sinkhorn-Knopp scaling step ($D_x V D_y \mathbf{1} = b$). | Inversely $ 1$-homogeneous; only non-expansive ($q=1$) in $d_T$, requiring positivity/primitive support on $V$ (Birkhoff) for strict projective contraction. |
| $\sigma > 0,\; p = 1$ | **Boundary-fixed (affine-slice) embedding:** For $\tilde{x}=(x,1) \in \mathbb{R}_{>0}^{n+1}$, $\tilde{V}=\begin{pmatrix} V & \sigma \\ 0^\top & 1 \end{pmatrix}$, $\tilde{b}=\begin{pmatrix} b \\ 1 \end{pmatrix}$, one has $\tilde{F}(x,1) = \tilde{b}\oslash(\tilde{V}\tilde{x}) = (F(x),1)$. | $\tilde{V}$ is block upper-triangular (neither symmetric nor doubly stochastic); homogeneity breaks, yielding **unconditional strict Thompson contraction for arbitrary $V \ge 0$** (including reducible, cyclic, $V=0$, or arbitrary spectral radius). |
| Variational ($V=V^\top \ge 0,\; \sigma > 0,\; p=1$) | Fixed point $x_i(\sigma_i + (Vx)_i)=b_i$ is the stationarity condition of $\Phi(x) = \frac{1}{2}x^\top V x + \sigma^\top x - \sum_{i=1}^n b_i \ln x_i$. **In Euclidean coordinates**, $\nabla^2 \Phi(x) = V + \operatorname{diag}(b_i/x_i^2)$ is convex on $\mathbb{R}_{>0}^n$ **if and only if $V \succeq 0$ (PSD)** (counterexample: $V=\begin{pmatrix}0&1\\1&0\end{pmatrix}$, $b=(1,1)$, $x=(2,2)$ gives $\det \nabla^2\Phi(2,2) = -15/16 < 0$). **By contrast, in log-cone / Thompson coordinates** ($u_i = \ln x_i \in \mathbb{R}^n$, Marshall & Olkin 1968), $\Psi(u) := \Phi(e^u) = \frac{1}{2}\sum_{i,j} V_{ij} e^{u_i + u_j} + \sum_i \sigma_i e^{u_i} - \sum_i b_i u_i$ is **strictly convex (log-convex) on $\mathbb{R}^n$ for every $V = V^\top \ge 0$ and $\sigma > 0$ without requiring $V \succeq 0$**. Moreover, at the fixed point $D_{x^*} \nabla^2 \Phi(x^*) D_{x^*} = \operatorname{diag}(\sigma_i x^*_i) + \frac{1}{2}\sum_{i,j} V_{ij} x^*_i x^*_j (e_i+e_j)(e_i+e_j)^\top \succ 0$, so $x^*$ is also a strict local minimum in Euclidean space. | Unlike multiplicative KL-relaxed unbalanced OT (Chizat et al., 2018), this is an **additively $\sigma$-regularized** inverse cone problem; convexity holds unconditionally in natural Thompson log-coordinates rather than Euclidean coordinates. |

## 2. Main Theorems (Separation of Lean 4 Core vs. Analytical/Numerical Scope)

The 26 main theorems below are mechanically verified across three Lean 4 files (0 `sorryAx`, accepted by 6 independent kernels). Each subsection explicitly separates the exact statement proved in Lean 4 from analytical/numerical extensions (complex spectrum, Perron-Frobenius theory, open-neighborhood local attraction, and the 4-quadrant basin partition).

### 2A. Pure Algebraic Core (`divnorm_thompson_core.lean`, arbitrary `OrdField K`, 0 Mathlib)

#### Theorem 1 — Antitonicity, 2-Step Trapping Box, and Box Invariance (every $p \ge 1, \sigma_i > 0$)
Let $U_i := b_i / \sigma_i > 0$ and $L := F(U)$.
1. **Antitonicity (`DivNormSys.F_antitone`):** $ 0 < x \le y \implies 0 < F(y) \le F(x)$.
2. **Universal upper bound (`DivNormSys.F_le_U`):** $\forall x > 0,\; F(x) \le U$.
3. **2-step trapping box (`DivNormSys.two_step_trapping`):** $\forall x > 0,\; L \le F(F(x)) \le U$.
4. **Box invariance (`DivNormSys.box_invariant`):** $L \le x \le U \implies L \le F(x) \le F(L) \le U$.

#### Theorem 2A — Logarithm-Free Algebraic Thompson-Ratio Contraction and Uniqueness ($p = 1, \sigma_i > 0$)
Let `RatioBound alpha x y` ($ 1 \le \alpha$ and $\forall i,\; x_i \le \alpha y_i \wedge y_i \le \alpha x_i$; i.e. $R(x,y) = e^{d_T(x,y)} \le \alpha$) denote the logarithm-free multiplicative form of the Thompson part metric. For any upper box $W > 0$, set
$$q_W := \max_{1 \le i \le n} \frac{(V W)_i}{\sigma_i + (V W)_i} < 1.$$
- **Unified Contraction (`DivNormSys.ratio_contraction_general`):** For $p=1$ and $ 0 < x, y \le W$, $R(F(x), F(y)) - 1 \le q_W \cdot (R(x,y) - 1)$.
- **Unconditional Fixed-Point Uniqueness (`DivNormSys.fixed_point_unique`):** For any $V \ge 0$, if $F(x)=x$ and $F(y)=y$ ($x, y > 0$), then $x = y$.
- **Boundary Sharpness (`witness_qL_fails_on_LU`):** $n=1, p=1, b=10, \sigma=1, v=1$, $x=10, y=9 \in [L, U]$: $q_L = 110/131 < 9/10 < 10/11 = q_U$.

**Lean 4 Scope Caveat (`divnorm_thompson_core.lean`):**
- Because `classical` is used in `kmax`, `DivNormSys.ratio_contraction_general` and `DivNormSys.fixed_point_unique` carry `[propext, Classical.choice, Quot.sound]` in their axiom dump (they are not choice-free Pure-Init).
- `witness_sigma0_period2`, `witness_p2_bifurcation_and_wta`, and `witness_qL_fails_on_LU` are direct `by decide` witnesses of `Nat` cross-multiplication inequalities, not symbolic theorems linked to `DivNormSys.F`.
- `duality_n1_n2` proves the logical equivalence `(f x2 = x1 /\ f x1 = x2) <-> (f (f x1) = x1 /\ f x1 = x2)` for an abstract `f : K -> K`, unlinked to a concrete 2D `DivNormSys` instance.
- `partial_sigma_n3_bits78_contraction` proves only the algebraic identity $\frac{1}{\frac{1}{1+x_2} + \frac{1}{1+x_2}} = \frac{1+x_2}{1+1}$; weight-dependent escape and convergence to $ 1$ lie outside that Lean lemma.

### 2B. Full Existence, Global Convergence, $ 0 < p \le 1$ Generalization, and Analytical Sharpness over $\mathbb{R}$ (`divnorm_real_banach.lean`)

For any upper box $W \in \mathbb{R}_{>0}^n$, let $S_i(W) := \sum_{j=1}^n V_{ij} W_j^p$ and $q_{W, p} := \max_{1 \le i \le n} \frac{S_i(W)}{\sigma_i + S_i(W)} < 1$.

- **Unified Thompson Contraction (`dT_contraction_general`, `p_eq_one_recovers_qW`):** For all $ 0 < p \le 1$, $b > 0, \sigma > 0, V \ge 0$, $ 0 < x, y \le W \implies d_T(F(x), F(y)) \le (p \cdot q_{W, p})\, d_T(x, y)$, recovering $p \cdot q_{W,1} = q_W$ at $p=1$.
- **Unique Fixed Point, Global Convergence, and 1/2/3-Step Rate Bounds (`exists_fixed_point_in_box`, `exists_unique_fixed_point_and_global_convergence`):** A unique fixed point $x^*$ exists inside $L \le x^* \le F(L) \le U$; for every $x_0 > 0$, $d_T(F^k(x_0), x^*) \le (p q_{U,p})^{k-1} d_T(F(x_0), x^*)$ ($k \ge 1$), $\le (p q_{U,p})^{k-2} d_T(L, U)$ ($k \ge 2$), and $\le (p q_{F(L),p})^{k-3} d_T(L, F(L))$ ($k \ge 3$).
- **Analytical Sharpness at $x = U$ (`sharpness_at_U`):** For $n=1$ and $y(\varepsilon) = U e^{-\varepsilon}$, every $\varepsilon > 0$ satisfies $\frac{p q}{1 + (1 + q) p \varepsilon} \le \frac{\ln F(y(\varepsilon)) - \ln F(U)}{\varepsilon} \le p q$, so the right-hand limit is exactly $p \cdot q_{U, p}$.

### 2C. $p = 2$ Bifurcation Duality and Partial $\sigma_i = 0$ Classification (`divnorm_thompson_core.lean`)

- **$p = 2$ Temporal-Spatial Duality (`period2_iff_vieta`, `duality_n1_n2`):** For $F(x) = \frac{b}{\sigma + v x^2}$, $(F(x_1)=x_2 \wedge F(x_2)=x_1) \iff (x_1 + x_2 = b/\sigma \wedge x_1 x_2 = \sigma/v)$, with exact threshold $b^2 v > 4 \sigma^3$ (see Section 2A scope caveat on `duality_n1_n2`).
- **Partial $\sigma_i = 0$ (`partial_sigma_n2_linear_escape`, `partial_sigma_n3_bits78_contraction`):** $n=2$ linear escape $F^2(x_1, x_2) = (\frac{x_1}{x_1+1}, 1 + x_2)$; $n=3$ `bits=78` weight-sensitive convergence (pure graph topology is insufficient for $n \ge 3$).

### 2D. $p > 1$ Regime: Jacobian Similarity, Spectral Boundary, $n = 1$ Global 2-Cycle IFF+Uniqueness, $n \ge 3$ Witness, and $n = 2$ Local-vs-Global Counterexample (`divnorm_p_gt_1_spectral.lean`)

#### Theorem 2D.1 — Fixed-Point Jacobian Identity, Real Spectral Similarity, and Perron-Frobenius / Continuous-Time Separation (`jacobian_partial_at_fixed_point`, `similarity_eigenvalue_iff`, `period_doubling_eigenvalue_iff`)
Setting $A^*_{ij} := \frac{V_{ij} (x^*_j)^p}{\sigma_i + S_i(x^*)}$, we have $\frac{\partial F_i}{\partial x_j}(x^*) = -p \, x^*_i A^*_{ij} (x^*_j)^{-1}$, i.e. $DF(x^*) = -p D_{x^*} A^* D_{x^*}^{-1}$.
- **Scope Proved in Lean 4 (Real Spectrum):** For every real $\lambda \in \mathbb{R}$ and $v \in \mathbb{R}^n \setminus \{0\}$, $\lambda \in \operatorname{spec}_{\mathbb{R}}(DF(x^*)) \iff -\lambda/p \in \operatorname{spec}_{\mathbb{R}}(A^*)$ and $\lambda = -1 \in \operatorname{spec}_{\mathbb{R}}(DF(x^*)) \iff 1/p \in \operatorname{spec}_{\mathbb{R}}(A^*)$. (Complex spectrum $\operatorname{spec}_{\mathbb{C}}(DF(x^*))$ and Perron-Frobenius theory for general asymmetric $A^* \ge 0$ are analytical results, not formalized in Lean 4.)
- **Perron-Frobenius and Exact Imprimitivity Period ($h = 2$) Condition (Analytical):** For $A^* \ge 0$, the local discrete-time spectral stability boundary is $p \cdot \rho(A^*) = 1$:
  1. If $A^*$ is **primitive** ($h = 1$), the sole eigenvalue on the unit circle at $p\rho(A^*) = 1$ is $\lambda = -1$ (pure period-doubling).
  2. The set of eigenvalues on the unit circle is **exactly $\{-1, +1\}$** if and only if $A^*$ is **irreducible** with imprimitivity period **exactly $h = 2$** (bipartite graph, e.g. $n = 2$ off-diagonal), where $\lambda = -1$ (period-doubling) and $\lambda = +1$ (spatial symmetry-breaking / winner-take-all) touch the unit circle simultaneously.
  3. If $A^*$ is irreducible with even period $h = 2m \ge 4$ (e.g. $n = 4$ directed cycle, $h = 4$), then at $p\rho(A^*) = 1$ **all roots $-e^{2\pi i r / h}$** (e.g. $\{\pm 1, \pm i\}$ for $h=4$) touch the unit circle simultaneously. For reducible $A^*$, the period of the spectral-radius-realizing strongly connected component (SCC) governs.
- **Discrete-Time vs. Continuous-Time (ORGaNICs) Stability Separation (Critical Neuroscience Distinction):** In continuous-time dynamics $\tau \dot{x} = -x + F(x)$ (or continuous-time ORGaNICs), the fixed-point Jacobian is $-I + DF(x^*)$ with eigenvalues $-1 - p\mu_k$. The positive Perron eigenvalue $\mu_1 = +\rho(A^*) > 0$ of a primitive $A^*$ yields $-1 - p\rho(A^*) < -1 < 0$ in continuous time and **never produces instability**. Thus the $p\rho(A^*) = 1 \implies \lambda = -1$ period-doubling bifurcation is **strictly an artifact of synchronous discrete-time (unrolled) iteration** or large-step forward-Euler discretization. Physical bifurcations shared with continuous-time cortical circuits are solely negative real eigenvalues $\mu = -1/p \implies \lambda = +1$ ($-1 - p\mu = 0$, spatial symmetry-breaking / WTA) and complex cyclic Hopf modes ($\operatorname{Re}(-p\mu) > 1$).

#### Theorem 2D.2 — Closed Threshold for $n = 1$ Across All $p > 1$ and Recovery of $p = 2$ (`n1_threshold_iff`, `n1_threshold_p2_recovers`)
For $n = 1, b, \sigma, v > 0, p > 1$, $p \cdot A^* \lesseqgtr 1 \iff b^p v (p - 1)^{p + 1} \lesseqgtr p^p \sigma^{p + 1}$, recovering $b^2 v = 4 \sigma^3$ at $p = 2$.

#### Theorem 2D.3 — Exact Global IFF for Genuine 2-Cycle Existence and Uniqueness at $n = 1$ (`n1_period2_global_iff`, `n1_period2_unique`)
For any $b, \sigma, v > 0$ and $p > 1$, a genuine positive 2-cycle ($ 0 < x_1 < x_2$) exists $\iff b^p v (p - 1)^{p + 1} > p^p \sigma^{p + 1}$, and is unique above threshold (proved constructively via strict monotonicity of $\Phi_p(w) = \frac{\sinh w \cdot (\sinh(pw))^p}{(\sinh((p-1)w))^{p+1}}$ under $x_2/x_1 = e^{2w}$, without invoking Schwarzian derivatives).

#### Theorem 2D.4 — Minimal Witnesses Showing $p \cdot q_{U, p} < 1$ Is Not Necessary for $n \ge 3$ (`witness_n3_qU_not_necessary`)
- **Primitive ($V > 0$) witness (Lean 4; since $J_3$ is symmetric, its complex spectrum is real):** $n = 3, p = 2, b = (7, 7, 7), \sigma = (4, 4, 4), V = J_3, x^* = (1, 1, 1)$: both $p \cdot q_{U, 2} = 294/211 > 1$ and $p \cdot q_{F(L), 2} \approx 1.220391 > 1$ fail, whereas $p \cdot \rho(A^*) = 6/7 < 1$.
- **Nilpotent witness (Python):** $n = 3, p = 2, b = (2, 2, 2), \sigma = (1, 1, 1), V = \text{upper-shift}$: $p \cdot q_{U, 2} = 8/5 > 1$, whereas $p \cdot \rho(A^*) = 0$ and exact convergence occurs in 3 steps from every $x_0 > 0$.

#### Theorem 2D.5 — Local Spectral Stability ($p \cdot \rho(A^*) < 1$) Does Not Imply Global Convergence for $n \ge 2, p > 1$ (`witness_n2_local_not_global`)
In the system $n = 2$, $p = 2$, $b = (6, 6)$, $\sigma = (2, 2)$, $V = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$:
1. **Two distinct positive fixed points (Lean 4):** $x^{(1)} = (1, 2)$ and $x^{(2)} = (2, 1)$ satisfy $F(x^{(1)}) = x^{(1)}$ and $F(x^{(2)}) = x^{(2)}$.
2. **Exact $A^*$ matrices and spectral bound (Lean 4; trace-zero $ 2 \times 2$ with positive product, so all complex eigenvalues are real):**
   $$A^*_{(1,2)} = \begin{pmatrix} 0 & 2/3 \\ 1/3 & 0 \end{pmatrix}, \qquad A^*_{(2,1)} = \begin{pmatrix} 0 & 1/3 \\ 2/3 & 0 \end{pmatrix}, \qquad \mu^2 = \frac{2}{9} \implies p \cdot \rho(A^*) = \frac{2\sqrt{2}}{3} \approx 0.942809 < 1.$$
3. **Absence of a single global attractor (Lean 4 + analytical scope separation):** In Lean 4, `witness_n2_local_not_global` (`hno_glob`) proves `not exists x_glob, forall x0 > 0, F^[k](x0) -> x_glob` directly from the constant trajectories $x_0 = (1,2)$ and $x_0 = (2,1)$ having distinct limits. Open-neighborhood local asymptotic attraction ($\rho(DF(x^*)) < 1$) and the full 4-quadrant basin partition below are established analytically via $F^2(x_1, x_2) = (f(f(x_1)), f(f(x_2)))$ ($f(t) = \frac{6}{2+t^2}$) and verified on a 576-point Python grid:
4. **Full 4-quadrant basins of attraction and third attractor $(1,1) \leftrightarrow (2,2)$ (analytical + Python):** $\mathbb{R}_{>0}^2$ partitions across the unstable symmetric fixed point $x_{\text{sym}} \approx 1.456164246136$ ($x_{\text{sym}}^3 + 2x_{\text{sym}} = 6$, $p \cdot \rho(A^*_{\text{sym}}) \approx 1.029224 > 1$) into 4 open quadrants:
   - $Q_2 = \{x_1 < x_{\text{sym}} < x_2\} \longrightarrow (1, 2)$ (108/108 grid points, `max_err = 3.11e-15`),
   - $Q_4 = \{x_2 < x_{\text{sym}} < x_1\} \longrightarrow (2, 1)$ (108/108 grid points, `max_err = 3.11e-15`),
   - $Q_1 \cup Q_3 = \{x_1, x_2 > x_{\text{sym}}\} \cup \{x_1, x_2 < x_{\text{sym}}\} \longrightarrow (1, 1) \leftrightarrow (2, 2)$ locally stable period-2 cycle ($DF^2 = \frac{8}{9} I_2$; 360/360 grid points, `max_err = 3.11e-15`).

## 3. Minimal Testing, Sharpness, and Counterexample Witnesses

1. **Minimal $\sigma = 0, p = 1$ counterexample (`witness_sigma0_period2`, `Nat` `decide`):** $n=1, b=1, \sigma=0, v=1 \implies 2 \leftrightarrow 1/2$.
2. **Minimal $\sigma > 0, p = 2$ bifurcation, bistability, and local-vs-global counterexample (`witness_p2_bifurcation_and_wta`, `witness_n2_local_not_global`):** $b = (6,6), \sigma = (2,2), V = [[0,1],[1,0]], p=2$: fixed points $(1,2)$ and $(2,1)$ ($p\rho(A^*) = 2\sqrt{2}/3 < 1$) plus locally stable 2-cycle $(1,1) \leftrightarrow (2,2)$; no global attractor.
3. **Minimal $q_L$ boundary counterexample (`witness_qL_fails_on_LU`, `Nat` `decide`):** $n=1, p=1, b=10, \sigma=1, v=1, x=10, y=9$: $q_L = 110/131 < 9/10 < 10/11 = q_U$.
4. **$ 0 < p \le 1$ analytical sharpness witness (`sharpness_at_U`):** $n=1, b=4, \sigma=1, v=1, U=4, y_\varepsilon = 4 e^{-\varepsilon}$ ($\varepsilon = 10^{-7}$): ratios $ 0.999999969 \dots 0.999999996$.
5. **Minimal $n = 3, p = 2$ primitive spectral witness (`witness_n3_qU_not_necessary`):** $b = (7,7,7), \sigma = (4,4,4), V = J_3 \implies p \cdot q_{U,2} = 294/211 > 1$, $p \cdot q_{F(L),2} > 1$, $p \cdot \rho(A^*) = 6/7 < 1$.
6. **Global convergence failure under strictly positive $V > 0$, unique fixed point, and $p \cdot \rho(A^*) < 1$ (exact rational counterexample, Section 6):** $n=2, p=2, \sigma=(1,1), V=\begin{pmatrix}1/50 & 2/5 \\ 8 & 16/25\end{pmatrix} > 0, b=(23/8, 319/25)$: unique fixed point $x^*=(5/2, 1/4)$ with $ 2\rho(A^*(x^*)) \approx 0.42065401 < 1$, yet a stable 2-cycle exists inside the trapping box $F^2(B_-) \subset \operatorname{int}(B_-)$.

## 4. Independent Reproducible Verification Raw Outputs

### 4.1 Six-Kernel Independent Lean 4 Verification Summary (`zenodo/lean_gate_stdout.txt`)
- **Verified files:** `divnorm_thompson_core.lean`, `divnorm_real_banach.lean`, `divnorm_p_gt_1_spectral.lean` (26 main theorems via `SIRA.txt` and `ANA_TEOREMLER.txt`).
- **Verification receipt:** `zenodo/lean_gate_stdout.txt` (exit code `0`, total wall time `256 s`, toolchain `leanprover/lean4:v4.37.0-rc1`, Mathlib `6ebcce37335bcb6bca64596e5d57bb3035648030`).

```text
== divnorm_thompson_core.lean sha256 6590d40c2032a618a911d142cf80927c813ca80717da5f61113c9c73825e71d7 satir 795
derleme rc=0 sure=3s
== divnorm_real_banach.lean sha256 6a2aac2a3c532266623c85c8e65d6c7afd878a9d7479b88c1f6d9bc409bc9adb satir 661
derleme rc=0 sure=11s
== divnorm_p_gt_1_spectral.lean sha256 30ad95dd6f1d124a0c1d92d5393d20a029df5c5ff5a169a9f2a63d905307535b satir 1163
derleme rc=0 sure=34s
== aksiyom dokumu
== bagimsiz cekirdekler
disa aktarim rc=0 satir=3237866 sure=20s
cekirdek Lean default: KABUL
cekirdek Lean paranoid: KABUL
cekirdek lean4lean: KABUL checked 28158 declarations
cekirdek nanoda: KABUL
cekirdek con-leche: KABUL con-leche: accepted 28161 declarations (--verified)
cekirdek con-ron: KABUL con-ron: accepted 28161 declarations (--verified)
cekirdek aksiyomlari: Uses axioms: propext, Classical.choice, Quot.sound | success
cekirdek suresi 163s
KAPI=GECTI (yalniz mekanik kosullar; ifade denetimi okurun isidir)
```

### 4.2 Axiom Dump (26 Main Theorems, 0 `sorryAx`)
```text
'DivNormThompson.DivNormSys.F_antitone' depends on axioms: [propext]
'DivNormThompson.DivNormSys.two_step_trapping' depends on axioms: [propext]
'DivNormThompson.DivNormSys.box_invariant' depends on axioms: [propext]
'DivNormThompson.DivNormSys.ratio_contraction_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'DivNormThompson.DivNormSys.fixed_point_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'DivNormThompson.period2_iff_vieta' depends on axioms: [propext]
'DivNormThompson.duality_n1_n2' does not depend on any axioms
'DivNormThompson.partial_sigma_n2_linear_escape' depends on axioms: [propext]
'DivNormThompson.partial_sigma_n3_bits78_contraction' depends on axioms: [propext]
'DivNormThompson.witness_sigma0_period2' does not depend on any axioms
'DivNormThompson.witness_p2_bifurcation_and_wta' does not depend on any axioms
'DivNormThompson.witness_qL_fails_on_LU' does not depend on any axioms
'DivNormReal.System.p_eq_one_recovers_qW' depends on axioms: [propext, Classical.choice, Quot.sound]
'DivNormReal.System.dT_contraction_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'DivNormReal.System.exists_fixed_point_in_box' depends on axioms: [propext, Classical.choice, Quot.sound]
'DivNormReal.System.exists_unique_fixed_point_and_global_convergence' depends on axioms: [propext, Classical.choice, Quot.sound]
'DivNormReal.sharpness_at_U' depends on axioms: [propext, Classical.choice, Quot.sound]
'DivNormPgt1.jacobian_partial_at_fixed_point' depends on axioms: [propext, Classical.choice, Quot.sound]
'DivNormPgt1.similarity_eigenvalue_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'DivNormPgt1.period_doubling_eigenvalue_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'DivNormPgt1.n1_threshold_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'DivNormPgt1.n1_threshold_p2_recovers' depends on axioms: [propext, Classical.choice, Quot.sound]
'DivNormPgt1.n1_period2_global_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'DivNormPgt1.n1_period2_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'DivNormPgt1.witness_n3_qU_not_necessary' depends on axioms: [propext, Classical.choice, Quot.sound]
'DivNormPgt1.witness_n2_local_not_global' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 4.3 Unified Python Verification (`zenodo/divnorm_thompson_repro.py`, Tasks 1-6)
- **Reproduction output:** `zenodo/python_repro_stdout.txt` (`python3 -B divnorm_thompson_repro.py`, exit code `0`, stderr `0 B`), matching the 40/40 lines below verbatim.
- **Scope caveat (`0 < p < 1` ray perturbation):** Lines 110-131 of the script (`p in {0.1, 0.25, 0.5, 0.75, 0.9, 0.99}`, 6 x 500 = 3,000 cases) measure proportional **ray perturbations** $x = U$ and $y = U e^{-10^{-4}}$ (local sharpness at $x = U$), not arbitrary random pairs $(x, y) \in (0, U]^2$. General pair contraction is tested indirectly across the 473 full trajectories in Task 4 (random $x_0 \in [10^{-6}, 10^6]^n$, 0 violations) and proved analytically for all $ 0 < x, y \le W$ in `dT_contraction_general` inside `divnorm_real_banach.lean`.

```text
[p=1] cases=5346, pairs=32076, alg_viol=0, max_alg=0.999999999661, log_viol=0, max_log=0.999999999894
[p=0.1 ] viol=0, max(dF/(p*q_p*d))=0.999999998872
[p=0.25] viol=0, max(dF/(p*q_p*d))=0.999999998790
[p=0.5 ] viol=0, max(dF/(p*q_p*d))=0.999999999656
[p=0.75] viol=0, max(dF/(p*q_p*d))=0.999999999945
[p=0.9 ] viol=0, max(dF/(p*q_p*d))=0.999999999985
[p=0.99] viol=0, max(dF/(p*q_p*d))=0.999999999987
[sigma=0, p=1, n=1] b=1, sigma=0, v=1: 2 <-> 1/2 (EXACT)
[sigma>0, p=2, n=1&2] b=6, sigma=2, v=1: 1 <-> 2; b^2*v=36 > 4*sigma^3=32 (EXACT)
[q_L failure on [L,U]] qL=110/131 < emp=9/10 < qU=10/11 (EXACT)
n=2, sigma=[1,0]: {'escape_zero_row': 4, 'period2': 4, 'converge': 6, 'escape_0_inf_slow': 2}
n=3, sigma=[1,1,0]: {'escape_zero_row': 64, 'period2': 64, 'converge': 320, 'escape_0_inf_slow': 64}
n=3, sigma=[1,0,0]: {'escape_zero_row': 120, 'period2': 112, 'escape_0_inf_slow': 100, 'converge': 178, 'escape_0_inf': 2}
[global_rates 0<p<=1] trials=473, v_rate1=0, v_rate2=0, v_rate3=0
[sharpness_at_U p=0.25] target=0.146446609407, emp=0.146446604843, ratio=0.999999968836
[sharpness_at_U p=0.5 ] target=0.333333333333, emp=0.333333332048, ratio=0.999999996143
[sharpness_at_U p=0.75] target=0.554097093777, emp=0.554097088351, ratio=0.999999990207
[sharpness_at_U p=1.0 ] target=0.800000000000, emp=0.799999991252, ratio=0.999999989065
[jacobian_identity p>1] systems=450, max_fd_err=9.295e-10
[n=1 p=1.25] thresh=29.906976, below_gap=1.40e-05, above_2cycle=(1.69626,5.97355), resid=0.00e+00
[n=1 p=1.5 ] thresh=10.392305, below_gap=6.50e-06, above_2cycle=(0.94236,2.80849), resid=4.44e-16
[n=1 p=2.0 ] thresh=4.000000, below_gap=4.00e-06, above_2cycle=(0.64823,1.54266), resid=0.00e+00
[n=1 p=2.5 ] thresh=2.390730, below_gap=3.49e-06, above_2cycle=(0.58664,1.20636), resid=1.11e-16
[n=1 p=3.0 ] thresh=1.687500, below_gap=3.38e-06, above_2cycle=(0.57371,1.06420), resid=2.22e-16
[n=1 p=4.0 ] thresh=1.053498, below_gap=3.51e-06, above_2cycle=(0.58610,0.94844), resid=1.11e-16
[n=3 primitive witness] b=(7,7,7), sigma=(4,4,4), V=J3, p=2: x*=(1,1,1), p*qU=294/211 (1.393365) > 1, p*qL=1.220391 > 1, p*rho(A*)=6/7 (0.857143) < 1, conv_err=2.22e-16
[n=3 nilpotent witness] b=(2,2,2), sigma=(1,1,1), V=shift, p=2: p*qU=8/5 > 1, p*rho(A*)=0 < 1, 3-step exact err=0.00e+00
[n=2 symmetric saddle] x_sym=1.456164246136, p*rho(A*_sym)=1.029223835909 > 1
[n=2 fixed point (1,2)] A*=[[0,2/3],[1/3,0]], rho^2=2/9, p*rho(A*)=2*sqrt(2)/3=0.942809041582 < 1
[n=2 fixed point (2,1)] A*=[[0,1/3],[2/3,0]], rho^2=2/9, p*rho(A*)=2*sqrt(2)/3=0.942809041582 < 1
[n=2 basin Q2 (x1<x_sym<x2) -> (1,2)] 108/108
[n=2 basin Q4 (x2<x_sym<x1) -> (2,1)] 108/108
[n=2 basin Q1_Q3 (same side of x_sym) -> (1,1)<->(2,2)] 360/360
[n=2 basin max_err] {'(1,2)': 3.1086244689504383e-15, '(2,1)': 3.1086244689504383e-15, '(1,1)<->(2,2)': 3.1086244689504383e-15}
[n=2 traj Q2_to_1_2] x0=[0.5, 3.0] -> x1500=(1.000000000000,2.000000000000), x1501=(1.000000000000,2.000000000000)
[n=2 traj Q2_extreme] x0=[0.01, 100.0] -> x1500=(1.000000000000,2.000000000000), x1501=(1.000000000000,2.000000000000)
[n=2 traj Q4_to_2_1] x0=[3.0, 0.5] -> x1500=(2.000000000000,1.000000000000), x1501=(2.000000000000,1.000000000000)
[n=2 traj Q4_extreme] x0=[100.0, 0.01] -> x1500=(2.000000000000,1.000000000000), x1501=(2.000000000000,1.000000000000)
[n=2 traj Q3_to_p2] x0=[0.5, 0.6] -> x1500=(1.000000000000,1.000000000000), x1501=(2.000000000000,2.000000000000)
[n=2 traj Q1_to_p2] x0=[3.0, 4.0] -> x1500=(2.000000000000,2.000000000000), x1501=(1.000000000000,1.000000000000)
```

## 5. Literature Positioning: Known Results vs. Concrete Contribution

This note does not claim an isolated discovery in pure cone metric theory; rather, it unifies classical and contemporary results on the **discrete-time (unrolled) Carandini-Heeger divisive normalization operator** under a single 6-kernel Lean 4 formalization and clarifies its structural divergence from continuous-time ORGaNICs/SSN theory:

| Layer | Known Counterpart in Existing Literature | Concrete Contribution / Distinction Here |
| :--- | :--- | :--- |
| **`0 < p <= 1` Thompson contraction (`p * q_{W,p}`)** | Under $F = I_b \circ T_\sigma \circ L_V \circ P_p$, $I_b(u) = b\oslash u$ is a $d_T$-isometry, $P_p(x)=x^p$ a $p$-scaling, and $L_V(z)=Vz$ a non-expansive cone map (Thompson 1963; Lemmens & Nussbaum 2012, *Nonlinear Perron-Frobenius Theory*, Cor. 2.1.5 / Lem. 2.1.7; Krause 2015). Order-interval $d_T$-contractivity of positive vector translation $T_\sigma(s)=\sigma+s$ was established by **Nussbaum (1994, Lemma 3.9)**, **Lawson & Lim**, and **Herzog & Kunstmann (2017, *Numer. Funct. Anal. Optim.* 38(8):1008-1013, Thm. 2-3)**; wireless power-control **standard interference functions** (**Yates 1995**; **Krause 2001**) provide a related framework. | Instantiates the general cone contraction mechanism on the Carandini-Heeger operator with an explicit nested box chain ($U \to [L, U] \to [L, F(L)]$), certifying **1/2/3-step closed rate bounds** ($q_U$ vs improved $q_{F(L)}$), failure of $q_L$ in one step on $[L, U]$, and **calculus-free two-sided sharpness at $x = U$** across 6 Lean 4 kernels. |
| **Sinkhorn scaling and variational structure (`p = 1`)** | The $\sigma=0, p=1$ map $T(x)=b\oslash(Vx)$ is symmetric scaling (**Brualdi, Parter & Schneider 1966**; **Sinkhorn & Knopp 1967**); log-barrier potential convexity under $u = \ln x$ dates to **Marshall & Olkin (1968, *Numer. Math.* 12:83-90)** (survey: **Idel 2016, `arXiv:1609.06349`**). For multiplicative KL-relaxed unbalanced OT see Chizat et al. (2018). | Interprets semi-saturation $\sigma > 0$ as an $(n+1)\times(n+1)$ block upper-triangular boundary-fixed $(x,1)$ slice, explaining why primitivity/positivity preconditions vanish (covering $V=0$, reducible, or cyclic $V\ge 0$), and separates Euclidean ($V \succeq 0$) from log-cone ($V = V^\top \ge 0$) convexity boundaries. |
| **`n = 1, p > 1` 2-cycle threshold and `n = 2` bistability** | $F_i(x)=b_i/(\sigma_i + \sum_j V_{ij} x_j^p)$ is a **Hill-type mutual repression** network in synthetic biology; $n=2, V=[[0,1],[1,0]]$ is the symmetric **genetic toggle switch** (**Gardner, Cantor & Collins 2000, *Nature* 403:339-342**; **Cherry & Adler 2000, *J. Theor. Biol.* 203:117-133**). The 1D decreasing map $f(x)=b/(\sigma+vx^p)$ ($p>1$) has strictly negative Schwarzian derivative for all $x>0$; by **Singer (1978)** and **Liz & Rost (2010, *Nonlinear Anal. RWA* 11:1422-1430, Theorem 1)**, negative-Schwarzian S-maps satisfy global convergence for $|f'(x^*)|\le 1$ and a unique globally attracting 2-cycle for $|f'(x^*)|>1$. | Constructs an explicit **Schwarzian-free 2-cycle parameterization** via strict monotonicity of $\Phi_p(w)=\frac{\sinh w (\sinh(pw))^p}{(\sinh((p-1)w))^{p+1}}$ under $x_2/x_1 = e^{2w}$ and proves it in Lean 4 for all real $p>1$. |
| **Neuroscience / RNN stability (`ORGaNICs` / `SSN`)** | **Heeger (1992)**, **Carandini & Heeger (2012)**, continuous-time SSN circuits (**Rubin, Van Hooser & Miller 2015, *Neuron***), and continuous-time ORGaNICs local stability (**Rawat, Heeger & Martiniani, NeurIPS 2024**; **Morone, Rawat, Heeger & Martiniani, 2025, `bioRxiv 2025.05.16.654567`**). | Explicitly separates the $\lambda = -1$ period-doubling instability of **discrete-time (unrolled) divisive normalization** (absent in continuous-time ORGaNICs), proves that local $p \cdot \rho(A^*) < 1$ fails globally even for $V > 0$ with a unique fixed point, and establishes the monotone $F^2$ sandwich criterion as the exact global test. |

## 6. Closed Gaps, Refuted Conjecture, and Exact Global Convergence Criterion

### 6.1 Exact Rational Refutation of Former Open Question #1 ($V > 0$, Unique Fixed Point, $p \cdot \rho(A^*) < 1$)
The question left open in the initial draft — *"Whether local spectral stability ($p \cdot \rho(A^*) < 1$) guarantees global convergence for $n \ge 2, p > 1$ in primitive ($V > 0$) matrices whenever the fixed point is unique"* — was **REFUTED** during pre-release review (`independent_review_report.md`) via exact rational arithmetic and full Sturm root counting (re-verified in Python exact rational arithmetic):

- **Exact Rational Counterexample ($n = 2, p = 2, V > 0$ strictly positive / primitive):**
  $$\sigma = (1, 1), \qquad V = \begin{pmatrix} 1/50 & 2/5 \\ 8 & 16/25 \end{pmatrix} > 0, \qquad b = \left(\frac{23}{8},\; \frac{319}{25}\right).$$
- **Unique Fixed Point on All of $\mathbb{R}_{>0}^2$:** $x^* = \left(\frac{5}{2}, \frac{1}{4}\right)$ is an exact fixed point:
  $$F_1\!\left(\frac{5}{2}, \frac{1}{4}\right) = \frac{23/8}{1 + \frac{25}{200} + \frac{2}{80}} = \frac{23/8}{23/20} = \frac{5}{2}, \qquad F_2\!\left(\frac{5}{2}, \frac{1}{4}\right) = \frac{319/25}{1 + 50 + \frac{1}{25}} = \frac{319/25}{1276/25} = \frac{1}{4}.$$
  Substituting $x_2^2 = \frac{23/8 - x_1 - x_1^3/50}{(2/5)x_1}$ from the first equation into the second yields a degree-9 exact rational univariate polynomial whose full Sturm sign-variation root count over $(0, \infty)$ is **1**; hence no other positive fixed point exists in $\mathbb{R}_{>0}^2$.
- **Strong Local Spectral Stability ($p \cdot \rho(A^*(x^*)) < 1$):**
  $$A^*(x^*) = \begin{pmatrix} 5/46 & 1/46 \\ 625/638 & 1/1276 \end{pmatrix} > 0, \qquad 2 \cdot \rho(A^*(x^*)) \approx 0.42065401 < 1.$$
- **Failure of Global Convergence (Exact Rational Trapping Box + Stable 2-Cycle):** On the corners of the compact box $B_- := \left[\frac{1}{25}, \frac{1}{20}\right] \times \left[\frac{1}{15}, \frac{1}{10}\right]$, disjoint from $x^* = (5/2, 1/4)$, the order-preserving map $F^2 = F \circ F$ satisfies in exact rational arithmetic
  $$u = \left(\frac{1}{25}, \frac{1}{15}\right) < F^2(u) \approx (0.044712, 0.075996), \qquad F^2(v) \approx (0.045647, 0.077098) < v = \left(\frac{1}{20}, \frac{1}{10}\right).$$
  Consequently $F^2(B_-) \subset \operatorname{int}(B_-)$, so for every $x_0 \in B_-$ the even iterates $F^{2k}(x_0) \in B_-$ remain trapped and can **never converge** to the unique fixed point $x^*$; instead trajectories approach the stable 2-cycle $x_- \approx (0.045089, 0.076422) \longleftrightarrow x_+ \approx (2.868183, 12.509778)$.

### 6.2 Exact Global Convergence Criterion for All $p > 0$: Monotone $F^2$ Extremal-Orbit Sandwich
For every $p > 0, \sigma > 0, V \ge 0$, antitonicity of $F$ implies that $F^2 = F \circ F$ is **order-preserving (monotone)** on $[L, U]$ and sandwiches every trajectory $x_0 \in \mathbb{R}_{>0}^n$ via
$$L \le F^2(L) \le F^4(L) \le \dots \le x_- \le x_+ \le \dots \le F^4(U) \le F^2(U) \le U$$
with
$$F^{2k}(L) \le F^{2k+2}(x_0) \le F^{2k}(U)$$
where $x_- := \lim_{k\to\infty} F^{2k}(L)$ and $x_+ := \lim_{k\to\infty} F^{2k}(U)$ satisfy $F(x_-) = x_+$ and $F(x_+) = x_-$. Therefore, **a necessary and sufficient condition for global convergence on $\mathbb{R}_{>0}^n$ is $x_- = x_+$, equivalently $\lim_{k\to\infty} (F^{2k}(U) - F^{2k+1}(U)) = 0$ along a single extremal orbit.**

### 6.3 Remaining Open Problems and Software Module Specification
- **Remaining open problem:** Necessary and sufficient spectral/weight criteria beyond pure graph topology for mixed-weight partial $\sigma_i = 0$ systems ($n \ge 3$).
- **Stability Verifier Software Module Specification (per review Section 5.2):** An $O(n^2)$ zero-dependency verifier must not report `p * rho(A*) < 1` as global stability; instead it must operate in three tiers: (1) analytical global contraction certificate $p \cdot q_{F(L), p} < 1$ (`GLOBAL_CONTRACTIVE_CERTIFIED`), (2) monotone $F^2$ extremal-orbit sandwich from $u^{(0)}=L, v^{(0)}=U$ (`GLOBAL_SANDWICH_CONVERGED` or `NONGLOBAL_PERIOD2_BRACKET` with explicit $\{x_-, x_+\}$ witness), and (3) two-sided Collatz-Wielandt local spectral radius explicitly labeled `LOCAL_ASYMPTOTIC_ONLY`.
