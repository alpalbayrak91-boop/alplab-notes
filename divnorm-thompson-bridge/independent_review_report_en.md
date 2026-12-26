> **English Translation Note:** This is a complete English translation of the archived Turkish pre-revision review report [`zenodo/independent_review_report.md`](zenodo/independent_review_report.md) from Zenodo record `10.5281/zenodo.25620654`, preserved byte-for-byte in `./zenodo/`.
>
> **Archive Note (Pre-Revision Snapshot):** This mathematical review report was written on the initial 24 December 2026 draft of the technical note. The initial draft Lean line counts listed below (`554`, `415`, `659`) correspond to the snapshot prior to comment and formatting expansion; in the final frozen archive the three Lean files (`divnorm_thompson_core.lean`, `divnorm_real_banach.lean`, `divnorm_p_gt_1_spectral.lean`) have `795`, `661`, and `1163` lines respectively and passed the six-kernel verification (`lean_gate_stdout.txt`). All 6 corrections requested in this report were incorporated into `divnorm_thompson_technical_note.md`.

# Pre-Revision Mathematical Review Report — Divisive Normalization-Thompson Bridge

- **Review Type:** Conflict-free mathematical and formal verification audit (25 December 2026)
- **Audited Initial Draft:** `divnorm_thompson_technical_note.md` (pre-revision version dated 24 December 2026)
- **Audited Code and Certificates:**
  1. `divnorm_thompson_core.lean` (554 lines, 12 theorems)
  2. `divnorm_real_banach.lean` (415 lines, 5 theorems)
  3. `divnorm_p_gt_1_spectral.lean` (659 lines, 9 theorems)
  4. `divnorm_thompson_repro.py` (6-task pure Python stdlib script)
- **Scope:** Read-only independent verification and revision specification (pre-revision snapshot).

## 1. Executive Summary of Review (Pre-Revision)

- **Overall Verdict:** **Mathematical core is sound; suitable for release as a technical note archive once the 6 corrections below and full six-kernel Lean 4 verification are completed.**
  1. **Mathematical Core:** The `0 < p <= 1` Thompson part-metric contraction (`p * q_{W,p} < 1`), closed-box invariance, unique positive fixed point on `R_{>0}^n` with 1/2/3-step rate bounds, calculus-free two-sided sharpness at `x = U`, `p > 1` fixed-point Jacobian similarity `DF(x*) = -p D_{x*} A* D_{x*}^{-1}`, exact global 2-cycle necessary-and-sufficient threshold and uniqueness at `n = 1` via hyperbolic `Phi_p(w)` reduction, and the `n = 2, 3` witnesses are **algebraically and analytically correct**. Source inspection of the 26 theorems across the three Lean files confirms zero `sorry`, custom `axiom`, `admit`, or vacuous hypotheses.
  2. **Mandatory Pre-Release Fixes (Factual and Scope Errors):** Prior to release, the note must fix **2 mathematical factual/assumption errors** documented in Section 3 (the false Euclidean convexity claim in Section 1; the missing irreducibility/`h=2` condition and continuous-time vs. discrete-time bifurcation distinction in Section 2D.1), **2 Lean-statement scope overstatements** (complex spectrum and local asymptotic attraction not proved in Lean; `Nat` `decide` witnesses and abstract `duality_n1_n2` scope in the pure Core file), and **the refutation of Section 6 Open Question #1 via an exact rational counterexample found in this review**.
  3. **Independent Lean Gate Requirement:** The initial cloud Lean gate run stopped prior to compilation (`pre-compilation missing-manifest rejection`) not because of a theorem error, but because `SIRA.txt` and `ANA_TEOREMLER.txt` were absent from the flat directory. That run **cannot be counted as an independent Lean compilation pass**; the 3 Lean files must pass the 6-kernel gate (`6/6 kernels ACCEPTED`) with manifest files present.
  4. **Publication and Software Module Routing Summary:**
     - **Software Module (`O(n^2)` stability verifier): `CONDITIONALLY WARRANTED`.** However, the naive 3-number (`p*q_U`, `p*q_L`, `p*rho(A*)`) check proposed in the initial draft **fails to certify global convergence** (this review proves that a stable 2-cycle can coexist even when `V > 0` and the fixed point is **unique**). The module must implement the **monotone `F^2` extremal-orbit sandwich (`F^{2k}(L)` vs `F^{2k}(U)`)** and **two-sided Collatz-Wielandt spectral bounds** in Section 5.2.
     - **Standalone journal/arXiv paper: `HOLD / DEFER AT THIS STAGE`.** Framed as a pure mathematics paper, it risks direct novelty overlap with Herzog-Kunstmann (2017) / Lawson-Lim vector-translation contraction, Marshall-Olkin (1968) log-barrier scaling, Gardner et al. / Cherry-Adler (2000) genetic toggle-switch thresholds, and Singer (1978) / Liz-Rost (2010) negative-Schwarzian 1D S-map literature. Only after all fixes, literature positioning, the `V > 0` unique-fixed-point counterexample + monotone `F^2` exact criterion, and the 6-kernel Lean gate are complete could a focused computational neuroscience/ML note on **structural differences between unrolled discrete-time divisive normalization layers and continuous-time ORGaNICs** be reconsidered.

## 2. Audit of Independent Cloud Runs (Python Exact Match vs. Lean Manifest Block)

### 2.1 Independent Python Reproduction
- **Run Record:** Cloud verification environment (4 vCPU, 15 GB RAM), completed `2026-12-24T21:09:52Z`, wall time `14 s`, exit code `0`, `stderr.txt` empty (`0` bytes).
- **Raw Output Comparison:** All 40 lines of `python_repro_stdout.txt` were compared programmatically against the raw output block in Section 4.4 of the draft note, confirming **40/40 character-for-character agreement (`0` diffs)**:
  - Task 1 (`p = 1`): `cases=5346, pairs=32076, alg_viol=0, max_alg=0.999999999661, log_viol=0, max_log=0.999999999894`; for `p in {0.1, 0.25, 0.5, 0.75, 0.9, 0.99}`, `viol=0` across 3,000 cases, max ratio `0.999999999987`.
  - Task 2 (exact witnesses): `sigma=0, p=1` (`2 <-> 1/2`), `sigma>0, p=2` (`1 <-> 2`, `36 > 32`), `q_L` one-step counterexample (`110/131 < 9/10 < 10/11`).
  - Task 3 (partial `sigma_i = 0` binary topology census, total `16 + 512 + 512 = 1,040` matrices): all three distribution rows matched verbatim.
  - Task 4 (`0 < p <= 1` 1/2/3-step global rate bounds and sharpness at `x = U`): `trials=473, v_rate1=0, v_rate2=0, v_rate3=0`; sharpness ratios `0.999999968836 .. 0.999999996143` across `p in {0.25, 0.5, 0.75, 1.0}`.
  - Task 5 (`p > 1` Jacobian and spectral checks): `systems=450, max_fd_err=9.295e-10`; `n=1` sub-threshold gap and super-threshold 2-cycle residual (`<= 4.44e-16`) across six `p` values; `n=3` primitive (`p*qU=294/211 > 1`, `p*rho=6/7 < 1`) and nilpotent (`p*qU=8/5 > 1`, exact convergence in 3 steps) witnesses.
  - Task 6 (`n = 2` bistable basin map): `x_sym = 1.456164246136`, `Q2 -> (1,2)` `108/108`, `Q4 -> (2,1)` `108/108`, `Q1 U Q3 -> (1,1)<->(2,2)` `360/360`, `max_err = 3.1086244689504383e-15`.
- **Script Scope Caveat:** Lines 110-131 of `divnorm_thompson_repro.py` test proportional ray perturbations `x = U` and `y = U * exp(-1e-4)` (measuring local sharpness) rather than arbitrary random pairs `(x, y) in (0, U]^2`. General pairs are tested indirectly across the 473 full trajectories in Task 4 and proved analytically in `dT_contraction_general` (`divnorm_real_banach.lean`), so the prose description must clarify that those 3,000 cases are ray perturbations.

### 2.2 Initial Draft Lean Run Halted by Missing Manifest
- **Run Record:** Completed `2026-12-24T21:09:25Z`, duration `17 s`, exit code `1` (`SIRA.txt` and `ANA_TEOREMLER.txt` missing prior to compilation).
- **Assessment:** Neither the Lean compiler nor the 6 independent kernels ran on that initial attempt. Full line-by-line reading of the 3 `.lean` files confirmed consistent Mathlib API usage (`Real.add_one_le_exp`, `cauchySeq_of_le_geometric`, `Real.hasDerivAt_rpow_const`, `exists_hasDerivAt_eq_slope`, `intermediate_value_Icc`) and zero `sorry`, requiring a clean rerun with `SIRA.txt` and `ANA_TEOREMLER.txt` to obtain `6/6 kernels ACCEPTED` *(subsequently completed in `lean_gate_stdout.txt`)*. 

## 3. Mathematical Audit: Factual Errors, Missing Assumptions, and Refuted Open Conjecture

### 3.1 [FACTUAL ERROR #1] Section 1 Table Row 3 — False Euclidean Convexity Claim
- **Draft Claim:** Asserted that for `V = V^T, p = 1`, the fixed-point equation is the exact KKT stationarity condition of a *"convex function"* $\Phi(x) = \frac{1}{2} x^\top V x + \sigma^\top x - \sum_{i=1}^n b_i \ln x_i$ on $\mathbb{R}_{>0}^n$.
- **Error and Concrete Counterexample:** On $\mathbb{R}_{>0}^n$, $\nabla^2 \Phi(x) = V + \operatorname{diag}(b_1/x_1^2, \dots, b_n/x_n^2)$ with $\lim_{t\to\infty} \nabla^2 \Phi(t\mathbf{1}) = V$. Hence Euclidean convexity on $\mathbb{R}_{>0}^n$ holds **if and only if $V \succeq 0$ (PSD)**; symmetric nonnegativity $V = V^\top \ge 0$ is insufficient. For $V = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, $b=(1,1)$, $x=(2,2)$, $\nabla^2 \Phi(2,2) = \begin{pmatrix} 1/4 & 1 \\ 1 & 1/4 \end{pmatrix}$ has $\det \nabla^2 \Phi(2,2) = -15/16 < 0$.
- **Correction:** $\Phi(x)$ is Euclidean-convex only when $V \succeq 0$, whereas in **Thompson / log-cone coordinates** ($u_i = \ln x_i \in \mathbb{R}^n$, Marshall & Olkin 1968), $\Psi(u) := \Phi(e^u) = \frac{1}{2}\sum_{i,j} V_{ij} e^{u_i + u_j} + \sum_i \sigma_i e^{u_i} - \sum_i b_i u_i$ is **strictly convex on $\mathbb{R}^n$ for every $V = V^\top \ge 0$ and $\sigma > 0$**, and $D_{x^*} \nabla^2 \Phi(x^*) D_{x^*} \succ 0$ ensures $x^*$ is a strict Euclidean local minimum.

### 3.2 [FACTUAL / ASSUMPTION ERROR #2] Section 2D.1 — Perron-Frobenius Statement and Discrete vs. Continuous Time
- **Missing Irreducibility and `h = 2` Condition:** By Frobenius's theorem, the unit-circle eigenvalue set at $p\rho(A^*)=1$ is $\{\pm 1\}$ precisely when $A^*$ is **irreducible** with imprimitivity period **exactly $h = 2$**; for even periods $h = 2m \ge 4$, all $-e^{2\pi i r / h}$ touch the unit circle simultaneously (and for reducible $A^*$, the spectral-radius-realizing SCC governs).
- **Neuroscience Distinction (Discrete vs. Continuous Time):** In continuous-time $\tau \dot{x} = -x + F(x)$ (or ORGaNICs), fixed-point Jacobian eigenvalues are $-1 - p\mu_k$, so a positive Perron root $\mu_1 = +\rho(A^*) > 0$ gives $-1 - p\rho(A^*) < -1 < 0$ and never destabilizes the circuit. Period-doubling ($\lambda = -1$) is specific to synchronous discrete-time iteration or coarse forward-Euler steps.

### 3.3 [DEFINITION-LEAN SCOPE DISTINCTION #1] Unformalized Links Under "All Proved in Lean 4"
1. **Real vs. Complex Eigenvalues:** `similarity_eigenvalue_iff`, `witness_n3_qU_not_necessary`, and `witness_n2_local_not_global` quantify over real eigenvalues/eigenvectors (`mu : R`, `v : Fin n -> R`); complex spectra and Perron-Frobenius are not formalized in Lean.
2. **Local Asymptotic Stability and 4-Quadrant Basin Map:** `witness_n2_local_not_global` (`hno_glob`) rules out a universal limit using the constant trajectories $x_0=(1,2)$ and $x_0=(2,1)$, without proving open-neighborhood attraction or the 4-quadrant partition inside Lean.

### 3.4 [DEFINITION-LEAN SCOPE DISTINCTION #2] `divnorm_thompson_core.lean` Details
- `witness_sigma0_period2`, `witness_p2_bifurcation_and_wta`, and `witness_qL_fails_on_LU` are `Nat` `by decide` inequalities unlinked to `DivNormSys.F`.
- `duality_n1_n2` is proved for an abstract `f : K -> K`.
- `partial_sigma_n3_bits78_contraction` proves only $\frac{1}{\frac{1}{1+x_2}+\frac{1}{1+x_2}} = \frac{1+x_2}{1+1}$.
- `kmax` uses `classical`, introducing `Classical.choice`.

### 3.5 [CRITICAL DIRECTION FIX] Exact Rational Refutation of Section 6 Open Question #1 and Exact Global Criterion
The draft proposed testing whether $p \cdot \rho(A^*) < 1$ implies global convergence for $n \ge 2, p > 1$ when $V > 0$ and the fixed point is unique. **This conjecture is REFUTED by exact rational arithmetic and Sturm root counting:**
- **Counterexample ($n = 2, p = 2, V > 0$):** $\sigma = (1, 1)$, $V = \begin{pmatrix} 1/50 & 2/5 \\ 8 & 16/25 \end{pmatrix} > 0$, $b = (23/8, 319/25)$.
- **Unique Fixed Point on $\mathbb{R}_{>0}^2$:** $x^* = (5/2, 1/4)$, verified unique via degree-9 univariate reduction with Sturm root count **1** on $(0, \infty)$.
- **Local Spectral Stability:** $A^*(x^*) = \begin{pmatrix} 5/46 & 1/46 \\ 625/638 & 1/1276 \end{pmatrix} > 0$, $ 2 \cdot \rho(A^*(x^*)) \approx 0.42065401 < 1$.
- **Trapped 2-Cycle:** On $B_- := [1/25, 1/20] \times [1/15, 1/10]$, $u < F^2(u)$ and $F^2(v) < v$ in exact rational arithmetic, trapping even iterates inside $B_-$ toward $x_- \approx (0.045089, 0.076422) \longleftrightarrow x_+ \approx (2.868183, 12.509778)$.
- **Exact Global Criterion (Monotone $F^2$ Sandwich):** Since $F^2$ is monotone on $[L, U]$, global convergence on $\mathbb{R}_{>0}^n$ holds if and only if $x_- = x_+$, i.e., $\lim_{k\to\infty}(F^{2k}(U) - F^{2k+1}(U)) = 0$.

## 4. Literature and Originality Assessment

| Layer | Known Literature Counterpart | Genuine Contribution / Distinction |
| :--- | :--- | :--- |
| **`0 < p <= 1` Thompson contraction** | Lemmens & Nussbaum (2012); Nussbaum (1994, Lem. 3.9); Lawson & Lim; Herzog & Kunstmann (2017, Thm. 2-3); Yates (1995); Krause (2001). | Explicit nested box chain ($U \to [L,U] \to [L,F(L)]$), 1/2/3-step closed rates, one-step failure of `q_L`, and calculus-free sharpness at `x=U` certified in Lean 4. |
| **Sinkhorn & variational (`p = 1`)** | Brualdi, Parter & Schneider (1966); Sinkhorn-Knopp (1967); Marshall & Olkin (1968); Idel (2016). | Block upper-triangular `(x,1)` affine slice removing primitivity requirements; Euclidean PSD vs. log-cone convexity split. |
| **`n = 1, p > 1` 2-cycle & `n = 2` bistability** | Gardner, Cantor & Collins (2000); Cherry & Adler (2000); Singer (1978); Liz & Rost (2010, Thm. 1). | Schwarzian-free constructive parameterization via strict monotonicity of hyperbolic `Phi_p(w)` proved in Lean 4 for all real `p > 1`. |
| **Neuroscience / RNN (`ORGaNICs` / `SSN`)** | Rawat, Heeger & Martiniani (NeurIPS 2024); Morone et al. (2025); Rubin, Van Hooser & Miller (2015). | Unified Thompson contraction (`0 < p <= 1`) and separation of discrete-time period-doubling (`lambda = -1`) from continuous-time ORGaNICs. |

## 5. Concrete Routing for Publication and Software Module

### 5.1 Standalone Journal / Preprint Paper: **`HOLD / DEFER AT THIS STAGE`**
1. **Rationale:** Presented as a pure mathematics paper, it faces direct literature overlap with Herzog-Kunstmann (2017), Marshall-Olkin (1968), and Singer (1978) / Liz-Rost (2010).
2. **Re-opening Gate (Short `q-bio.NC` / `cs.LG` Note Only If All 4 Conditions Hold):** Incorporate Sections 3.1-3.5 fixes and citations; center the motivation on discrete-time unrolled DN vs. continuous-time ORGaNICs (`lambda = -1`); include the `V > 0` unique-fixed-point counterexample and monotone `F^2` criterion; pass `6/6` Lean 4 kernels.

### 5.2 Stability Verifier Software Module: **`CONDITIONALLY WARRANTED` (Revised Specification)**
1. **Tier 1 — Analytical Global Contraction Certificate (`O(n^2)` or `O(nnz(V))`):** Certify `p * q_{F(L), p} < 1` (`GLOBAL_CONTRACTIVE_CERTIFIED`).
2. **Tier 2 — Monotone `F^2` Extremal-Orbit Sandwich (`O(n^2)`/step, Exact Global Test for All `p > 0`):** Iterate `u^{(k+1)} = F^2(u^{(k)})`, `v^{(k+1)} = F^2(v^{(k)})` from `L, U` (`GLOBAL_SANDWICH_CONVERGED` vs. `NONGLOBAL_PERIOD2_BRACKET` returning `{x_-, x_+}`).
3. **Tier 3 — Local Spectral Radius (`LOCAL_ASYMPTOTIC_ONLY`):** Compute two-sided Collatz-Wielandt bounds on `p * rho(A*(x*))`, explicitly labeled local-only.
