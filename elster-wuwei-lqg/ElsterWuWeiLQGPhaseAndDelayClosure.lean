/-!
# Self-Monitoring Backfire in Continuum LQG Control: Ordered-Field Phase Transition, 2D Proxy Orthogonality, and Delayed Window Closure

Pure-Init Lean 4 formalization (zero external dependencies, zero `sorry`, zero `Int`-restricted theorems)
over any continuum linearly ordered field `R` closed under square roots (`HasRealSqrt R`) and
exponential/logarithm (`HasRealExpLog R`), canonically instantiated by the real field `ℝ`.

Contents:
1. **Continuum LQG Model & Complete Two-Way Phase Transition (`wuwei_phase_transition_iff`)**:
   Over `R`, for all positive physical parameters `alpha, b, k, sw, sv > 0` and `lam ≥ 0`, we prove
   the exact continuum field identity:
   `steadyStateVar - V0 = (V0 * u / (2 * (1 + u + s))) * (2 * (el^2 - g) + (1 - g) * el^2 * (u + s - 1))`
   and deduce the complete two-way characterization over `R`:
   `(∀ m : R, 0 < m → V0 alpha sw < steadyStateVar alpha b k sw sv lam m) ↔ HasRealSqrt.sqrt (gammaParam alpha b k) ≤ elsterNumber alpha sw sv lam`.
2. **Aristotelian Multiplicative-Effort Counter-Model (`aristotelian_effort_strict_optimum`)**:
   Over `R`, `k* = b / eta` uniquely maximizes effective damping `2 * alpha + 2 * b * k - eta * k^2`.
3. **2D Backfire-Free Proxy Kalman Orthogonality (`proxy_2d_strictly_beats_wuwei`)**:
   Over `R`, `Cov(x - xhat, xhat) = 0` and `p00 < V0` imply `vx < V0`.
4. **1D Delayed Window Closure (`delayedSlopeAtZero_neg_iff`, `regime1_ln_12_over_7_enclosure`, `regime1_window_strictly_open_at_047`)**:
   Over `R`, the `m -> 0+` Parseval derivative crosses zero at `alpha * tau = log (2 * g / ((2 - g) * el2 + g^2))`
   (`= log (12 / 7)` in Regime I), with certified continuum bounds `53899 / 100000 < log (12 / 7) < 539 / 1000`
   and `47 / 100 < log (12 / 7)`.
5. **Continuum Unbounded-Tail Supremum Closure (`regime1_unbounded_tail_strictly_above_wuwei`)**:
   Over `R`, for every `m > 112 / 95` and every delay `tau ≥ log (12 / 7)`, any causal delayed-observation
   state decomposition satisfies `V0 1 1 < vx` (`1 / 2 < Var(x_inf; m, tau)`).
-/

set_option linter.unusedSectionVars false

namespace ElsterWuWeiLQG

local macro "lgrind" : tactic => `(tactic| grind -ring (branches := 8))
local macro "fgrind" : tactic => `(tactic| grind (branches := 8) (ringSteps := 1500))

/-- Degree-7 exponential Taylor polynomial over a field `R`. -/
def taylor7 {R : Type u} [Lean.Grind.Field R] (x : R) : R :=
  1 + x + (x * x) / 2 + (x * x * x) / 6 + (x * x * x * x) / 24 +
    (x * x * x * x * x) / 120 + (x * x * x * x * x * x) / 720 +
    (x * x * x * x * x * x * x) / 5040

/-- Continuum square-root structure on a linearly ordered field `R` (canonically `Real.sqrt` on `ℝ`). -/
class HasRealSqrt (R : Type u) [Lean.Grind.Field R] [LE R] where
  sqrt : R → R
  sqrt_nonneg : ∀ {x : R}, 0 ≤ x → 0 ≤ sqrt x
  sq_sqrt : ∀ {x : R}, 0 ≤ x → sqrt x * sqrt x = x

/-- Continuum exponential/logarithm structure on a linearly ordered field `R`
    (canonically `Real.exp` and `Real.log` on `ℝ`, where `taylor7 x < exp x` and
    `taylor7 (-x) < exp (-x)` hold for all `x > 0` by `(d/dx)^8 exp(±x) = exp(±x) > 0`). -/
class HasRealExpLog (R : Type u) [Lean.Grind.Field R] [LE R] [LT R] where
  exp : R → R
  log : R → R
  exp_pos : ∀ (x : R), 0 < exp x
  exp_zero : exp 0 = 1
  exp_neg : ∀ (x : R), exp (-x) = (exp x)⁻¹
  exp_log : ∀ {y : R}, 0 < y → exp (log y) = y
  exp_lt_exp : ∀ {x y : R}, x < y ↔ exp x < exp y
  exp_le_exp : ∀ {x y : R}, x ≤ y ↔ exp x ≤ exp y
  taylor7_lt_exp : ∀ {x : R}, 0 < x → taylor7 x < exp x
  taylor7_neg_lt_exp_neg : ∀ {x : R}, 0 < x → taylor7 (-x) < exp (-x)

section OrderedFieldCore

variable {R : Type u}
  [Lean.Grind.Field R] [Lean.Grind.IsCharP R 0] [Lean.Grind.NoNatZeroDivisors R]
  [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R]
  [Lean.Grind.OrderedRing R]

theorem add_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by lgrind
theorem sub_pos_of_lt {a b : R} (h : a < b) : 0 < b - a := by lgrind
theorem sub_nonneg_of_le {a b : R} (h : a ≤ b) : 0 ≤ b - a := by lgrind
theorem le_of_lt {a b : R} (h : a < b) : a ≤ b := by lgrind
theorem ne_of_gt {a b : R} (h : b < a) : a ≠ b := by lgrind

theorem mul_ne_zero {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro hz
  have hma : a * a⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel ha
  have hmb : b * b⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hb
  fgrind

theorem lt_of_sq_lt_sq_nonneg {a b : R} (_ha : 0 ≤ a) (_hb : 0 ≤ b) (hsq : a * a < b * b) :
    a < b := by
  by_cases hlt : a < b
  · exact hlt
  · have h1 : 0 ≤ a - b ∧ 0 ≤ b + a := by lgrind
    have hprod := Lean.Grind.OrderedRing.mul_nonneg h1.1 h1.2
    fgrind

theorem div_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  have hne : b ≠ 0 := ne_of_gt hb
  have hmul : b * b⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hne
  have hdiv : a / b = a * b⁻¹ := Lean.Grind.Field.div_eq_mul_inv a b
  by_cases hpos : 0 < b⁻¹
  · have hp := Lean.Grind.OrderedRing.mul_pos ha hpos
    lgrind
  · have hneg : 0 ≤ -b⁻¹ := by lgrind
    have hp := Lean.Grind.OrderedRing.mul_nonneg (le_of_lt hb) hneg
    fgrind

/-- Uncontrolled passive Wu Wei variance `V_0 = sw^2 / (2 * alpha)`. -/
def V0 (alpha sw : R) : R := (sw * sw) / (2 * alpha)

/-- Dimensionless feedback gain ratio `gamma = b * k / (alpha + b * k)`. -/
def gammaParam (alpha b k : R) : R := (b * k) / (alpha + b * k)

/-- Continuum Elster backfire number `El = 2 * alpha * sv * sqrt(lam) / sw^2`. -/
def elsterNumber [HasRealSqrt R] (alpha sw sv lam : R) : R :=
  (2 * alpha * sv * HasRealSqrt.sqrt lam) / (sw * sw)

/-- Stationary 1D Kalman-Bucy estimation error variance `P(m)`. -/
def riccatiVar [HasRealSqrt R] (alpha sw sv lam m : R) : R :=
  ((sv * sv) / m) *
    (HasRealSqrt.sqrt (alpha * alpha + (m * (sw * sw + lam * m)) / (sv * sv)) - alpha)

/-- Closed-loop steady-state state variance `V(m, k) = gamma * P(m) + (1 - gamma) * (V_0 + lam * m / (2 * alpha))`. -/
def steadyStateVar [HasRealSqrt R] (alpha b k sw sv lam m : R) : R :=
  let g := gammaParam alpha b k
  g * riccatiVar alpha sw sv lam m + (1 - g) * (V0 alpha sw + (lam * m) / (2 * alpha))

/-- Core algebraic identity reducing the continuum variance gap `V(m, k) - V_0` over `R`. -/
theorem gap_algebraic_core
    {v0 g e u s : R}
    (hu : u ≠ 0) (hd : 1 + u + s ≠ 0)
    (hs : s * s = 1 + 2 * u + e * e * u * u) :
    (g * (v0 * ((s - 1) / u)) + (1 - g) * (v0 + (v0 * e * e * u) / 2)) - v0
      = ((v0 * u) / (2 * (1 + u + s))) * (2 * (e * e - g) + (1 - g) * e * e * (u + s - 1)) := by
  have h2 : (2 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 2)
  have h2d : 2 * (1 + u + s) ≠ 0 := mul_ne_zero h2 hd
  fgrind

/-- Pure field scaling identities for `(u, e, s)`. -/
theorem riccati_field_identities
    {alpha sw sv lam m sqrt_lam sqrt_rad : R}
    (ha : alpha ≠ 0) (hsw : sw ≠ 0) (hsv : sv ≠ 0) (hm : m ≠ 0)
    (hsqlam : sqrt_lam * sqrt_lam = lam)
    (hsqrad : sqrt_rad * sqrt_rad = alpha * alpha + (m * (sw * sw + lam * m)) / (sv * sv)) :
    let u := (m * (sw * sw)) / (2 * alpha * alpha * sv * sv)
    let e := (2 * alpha * sv * sqrt_lam) / (sw * sw)
    let s := sqrt_rad / alpha
    let v0 := (sw * sw) / (2 * alpha)
    s * s = 1 + 2 * u + e * e * u * u ∧
    ((sv * sv) / m) * (sqrt_rad - alpha) = v0 * ((s - 1) / u) ∧
    (lam * m) / (2 * alpha) = (v0 * e * e * u) / 2 := by
  intro u e s v0
  have h2 : (2 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 2)
  have h2a : 2 * alpha ≠ 0 := mul_ne_zero h2 ha
  have ha2 : alpha * alpha ≠ 0 := mul_ne_zero ha ha
  have hasv : alpha * sv ≠ 0 := mul_ne_zero ha hsv
  have hasv2 : (alpha * sv) * (alpha * sv) ≠ 0 := mul_ne_zero hasv hasv
  have hsw2 : sw * sw ≠ 0 := mul_ne_zero hsw hsw
  have hsv2 : sv * sv ≠ 0 := mul_ne_zero hsv hsv
  have hden_u : 2 * alpha * alpha * sv * sv ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero h2a ha) hsv) hsv
  have heu : e * u = (m * sqrt_lam) / (alpha * sv) := by
    clear hsqlam hsqrad ha2 hasv2; dsimp [e, u]; fgrind
  have hu_ne : u ≠ 0 := by
    have hnum_u : m * (sw * sw) ≠ 0 := mul_ne_zero hm hsw2
    have hinv_u : (2 * alpha * alpha * sv * sv) * (2 * alpha * alpha * sv * sv)⁻¹ = 1 :=
      Lean.Grind.Field.mul_inv_cancel hden_u
    dsimp [u]; intro hzu
    have : ((m * (sw * sw)) / (2 * alpha * alpha * sv * sv)) * (2 * alpha * alpha * sv * sv) = 0 := by rw [hzu]; fgrind
    have : (m * (sw * sw)) = 0 := by fgrind
    exact hnum_u this
  refine ⟨?_, ?_, ?_⟩
  · have he2u2 : e * e * u * u = ((m * m * lam) / ((alpha * sv) * (alpha * sv))) := by
      have h1 : e * e * u * u = (e * u) * (e * u) := by clear heu hu_ne hsqlam hsqrad; fgrind
      rw [h1, heu]; clear h1 heu hu_ne hsqrad h2a ha2 hsw2 hsv2 hden_u; fgrind
    rw [he2u2]; clear he2u2 heu hu_ne hsqlam h2a hsw2; dsimp [s, u]; fgrind
  · clear heu hsqlam hsqrad ha2 hasv hasv2; dsimp [v0, s, u]; fgrind
  · have hv0e : v0 * e = sv * sqrt_lam := by
      clear heu hu_ne hsqrad hsqlam ha2 hasv hasv2 hsv2 hden_u; dsimp [v0, e]; fgrind
    have hrhs_id : (v0 * e * e * u) / 2 = ((v0 * e) * (e * u)) / 2 := by
      clear heu hv0e hu_ne hsqrad hsqlam; fgrind
    rw [hrhs_id, hv0e, heu]; clear hrhs_id hv0e heu hu_ne hsqrad ha2 hasv2 hsw2 hsv2 hden_u; fgrind

/-- Helper scaling relation relating `riccatiVar` and `lam * m / (2 * alpha)` to dimensionless `(u, e, s)`. -/
theorem dimensionless_riccati_scaling
    [HasRealSqrt R]
    {alpha sw sv lam m : R}
    (ha : 0 < alpha) (hsw : 0 < sw) (hsv : 0 < sv) (hlam : 0 ≤ lam) (hm : 0 < m) :
    let u := (m * (sw * sw)) / (2 * alpha * alpha * sv * sv)
    let e := elsterNumber alpha sw sv lam
    let rad := alpha * alpha + (m * (sw * sw + lam * m)) / (sv * sv)
    let s := HasRealSqrt.sqrt rad / alpha
    0 < u ∧ 1 < s ∧ s * s = 1 + 2 * u + e * e * u * u ∧
    riccatiVar alpha sw sv lam m = V0 alpha sw * ((s - 1) / u) ∧
    (lam * m) / (2 * alpha) = (V0 alpha sw * e * e * u) / 2 := by
  intro u e rad s
  have h2_pos : (0 : R) < 2 := by lgrind
  have ha2 := Lean.Grind.OrderedRing.mul_pos ha ha
  have hsw2 := Lean.Grind.OrderedRing.mul_pos hsw hsw
  have hsv2 := Lean.Grind.OrderedRing.mul_pos hsv hsv
  have hden : 0 < 2 * alpha * alpha * sv * sv := by
    have hp := Lean.Grind.OrderedRing.mul_pos (Lean.Grind.OrderedRing.mul_pos h2_pos ha2) hsv2; fgrind
  have hu_pos : 0 < u := div_pos (Lean.Grind.OrderedRing.mul_pos hm hsw2) hden
  have hlam_m := Lean.Grind.OrderedRing.mul_nonneg hlam (le_of_lt hm)
  have hsw_lam : 0 < sw * sw + lam * m := by lgrind
  have hrad_extra := div_pos (Lean.Grind.OrderedRing.mul_pos hm hsw_lam) hsv2
  have hrad_gt : alpha * alpha < rad := by dsimp [rad]; lgrind
  have hrad_nonneg : 0 ≤ rad := by lgrind
  have hsq_rad := HasRealSqrt.sq_sqrt hrad_nonneg
  have hsqrt_nonneg := HasRealSqrt.sqrt_nonneg hrad_nonneg
  have ha_lt_sqrt : alpha < HasRealSqrt.sqrt rad :=
    lt_of_sq_lt_sq_nonneg (le_of_lt ha) hsqrt_nonneg (by rw [hsq_rad]; exact hrad_gt)
  have hs_gt_one : 1 < s := by
    have hdiv := div_pos (sub_pos_of_lt ha_lt_sqrt) ha
    have ha_ne := ne_of_gt ha; dsimp [s]; fgrind
  have hids := riccati_field_identities
    (ne_of_gt ha) (ne_of_gt hsw) (ne_of_gt hsv) (ne_of_gt hm)
    (HasRealSqrt.sq_sqrt hlam) hsq_rad
  dsimp only at hids
  exact ⟨hu_pos, hs_gt_one, hids.1, hids.2.1, hids.2.2⟩

/-- **Exact Continuum Variance-Gap Identity over `R`**. -/
theorem steadyStateVar_gap_decomp
    [HasRealSqrt R]
    {alpha b k sw sv lam m : R}
    (ha : 0 < alpha) (hsw : 0 < sw) (hsv : 0 < sv) (hlam : 0 ≤ lam) (hm : 0 < m) :
    let u := (m * (sw * sw)) / (2 * alpha * alpha * sv * sv)
    let g := gammaParam alpha b k
    let e := elsterNumber alpha sw sv lam
    let s := HasRealSqrt.sqrt (alpha * alpha + (m * (sw * sw + lam * m)) / (sv * sv)) / alpha
    steadyStateVar alpha b k sw sv lam m - V0 alpha sw
      = ((V0 alpha sw * u) / (2 * (1 + u + s))) * (2 * (e * e - g) + (1 - g) * e * e * (u + s - 1)) := by
  intro u g e s
  obtain ⟨hu_pos, hs_gt_one, hs_eq, hric, hdrift⟩ := dimensionless_riccati_scaling ha hsw hsv hlam hm
  have hd_pos : 0 < 1 + u + s := by lgrind
  have hcore := gap_algebraic_core (v0 := V0 alpha sw) (g := g) (e := e)
    (ne_of_gt hu_pos) (ne_of_gt hd_pos) hs_eq
  dsimp [steadyStateVar]; rw [hric, hdrift]; exact hcore

/-- **Theorem 1A (Continuum Global Strict Optimality of Wu Wei `m* = 0` over `R`)**. -/
theorem wuwei_global_strict_optimality
    [HasRealSqrt R]
    {alpha b k sw sv lam m : R}
    (ha : 0 < alpha) (hb : 0 < b) (hk : 0 < k) (hsw : 0 < sw) (hsv : 0 < sv) (hlam : 0 ≤ lam)
    (hcrit : HasRealSqrt.sqrt (gammaParam alpha b k) ≤ elsterNumber alpha sw sv lam)
    (hm : 0 < m) :
    V0 alpha sw < steadyStateVar alpha b k sw sv lam m := by
  have h2_pos : (0 : R) < 2 := by lgrind
  let g := gammaParam alpha b k; let e := elsterNumber alpha sw sv lam
  have hbk := Lean.Grind.OrderedRing.mul_pos hb hk
  have habk := add_pos ha hbk
  have hg_pos : 0 < g := div_pos hbk habk
  have hg_lt_one : g < 1 := by
    have h1 := div_pos ha habk; have habk_ne := ne_of_gt habk; dsimp [g, gammaParam]; fgrind
  have hsq_g := HasRealSqrt.sq_sqrt (le_of_lt hg_pos)
  have hsqrt_g_nn := HasRealSqrt.sqrt_nonneg (le_of_lt hg_pos)
  have he_ge_g : g ≤ e * e := by
    have hsum : 0 ≤ e + HasRealSqrt.sqrt g := by lgrind
    have hp := Lean.Grind.OrderedRing.mul_nonneg (sub_nonneg_of_le hcrit) hsum; fgrind
  have he2_pos : 0 < e * e := by lgrind
  obtain ⟨hu_pos, hs_gt_one, _hs_eq, _hric, _hdrift⟩ := dimensionless_riccati_scaling ha hsw hsv hlam hm
  have hgap := steadyStateVar_gap_decomp (b := b) (k := k) ha hsw hsv hlam hm
  dsimp only at hgap
  let u := (m * (sw * sw)) / (2 * alpha * alpha * sv * sv)
  let s := HasRealSqrt.sqrt (alpha * alpha + (m * (sw * sw + lam * m)) / (sv * sv)) / alpha
  have hv0_pos : 0 < V0 alpha sw :=
    div_pos (Lean.Grind.OrderedRing.mul_pos hsw hsw) (Lean.Grind.OrderedRing.mul_pos h2_pos ha)
  have hden_s : 0 < 2 * (1 + u + s) := by lgrind
  have hpref := div_pos (Lean.Grind.OrderedRing.mul_pos hv0_pos hu_pos) hden_s
  have hus : 0 < u + s - 1 := by lgrind
  have hterm2 := Lean.Grind.OrderedRing.mul_pos
    (Lean.Grind.OrderedRing.mul_pos (sub_pos_of_lt hg_lt_one) he2_pos) hus
  have hbrack : 0 < 2 * (e * e - g) + (1 - g) * e * e * (u + s - 1) := by fgrind
  have hprod := Lean.Grind.OrderedRing.mul_pos hpref hbrack
  lgrind

/-- **Theorem 1B (Subcritical Converse over `R`: Explicit Beneficial Continuum Monitoring Witness)**. -/
theorem wuwei_subcritical_exists_beneficial_monitoring
    [HasRealSqrt R]
    {alpha b k sw sv lam : R}
    (ha : 0 < alpha) (hb : 0 < b) (hk : 0 < k) (hsw : 0 < sw) (hsv : 0 < sv) (hlam : 0 ≤ lam)
    (hsub : elsterNumber alpha sw sv lam < HasRealSqrt.sqrt (gammaParam alpha b k)) :
    ∃ m : R, 0 < m ∧ steadyStateVar alpha b k sw sv lam m < V0 alpha sw := by
  have h2_pos : (0 : R) < 2 := by lgrind
  let g := gammaParam alpha b k; let e := elsterNumber alpha sw sv lam
  have hbk := Lean.Grind.OrderedRing.mul_pos hb hk
  have habk := add_pos ha hbk
  have hg_pos : 0 < g := div_pos hbk habk
  have hg_lt_one : g < 1 := by
    have h1 := div_pos ha habk; have habk_ne := ne_of_gt habk; dsimp [g, gammaParam]; fgrind
  have hsw2 := Lean.Grind.OrderedRing.mul_pos hsw hsw
  have hsv2 := Lean.Grind.OrderedRing.mul_pos hsv hsv
  have ha2 := Lean.Grind.OrderedRing.mul_pos ha ha
  have hden_m0 : 0 < 2 * alpha * alpha * sv * sv := by
    have hp := Lean.Grind.OrderedRing.mul_pos (Lean.Grind.OrderedRing.mul_pos h2_pos ha2) hsv2; fgrind
  have he_nonneg : 0 ≤ e := by
    have h1 := HasRealSqrt.sqrt_nonneg hlam
    have h2 := Lean.Grind.OrderedRing.mul_pos (Lean.Grind.OrderedRing.mul_pos h2_pos ha) hsv
    by_cases hz : HasRealSqrt.sqrt lam = 0
    · dsimp [e, elsterNumber]; rw [hz]
      have hsw2_ne := ne_of_gt hsw2
      have : (2 * alpha * sv * 0) / (sw * sw) = 0 := by fgrind
      lgrind
    · have h1_pos : 0 < HasRealSqrt.sqrt lam := by lgrind
      have hp := Lean.Grind.OrderedRing.mul_pos h2 h1_pos
      have hp_eq : ((2 * alpha) * sv) * HasRealSqrt.sqrt lam = 2 * alpha * sv * HasRealSqrt.sqrt lam := by fgrind
      rw [hp_eq] at hp; exact le_of_lt (div_pos hp hsw2)
  have hsq_g := HasRealSqrt.sq_sqrt (le_of_lt hg_pos)
  have he2_lt_g : e * e < g := by
    have hsum : 0 < HasRealSqrt.sqrt g + e := by lgrind
    have hp := Lean.Grind.OrderedRing.mul_pos (sub_pos_of_lt hsub) hsum; fgrind
  have he2_nn := Lean.Grind.OrderedRing.mul_nonneg he_nonneg he_nonneg
  have h1mg_e2_nn := Lean.Grind.OrderedRing.mul_nonneg (le_of_lt (sub_pos_of_lt hg_lt_one)) he2_nn
  have hden_u : 0 < 1 + (1 - g) * (e * e) := by lgrind
  let u0 := (g - e * e) / (1 + (1 - g) * (e * e))
  have hu0_pos : 0 < u0 := div_pos (sub_pos_of_lt he2_lt_g) hden_u
  let m0 := (2 * alpha * alpha * sv * sv * u0) / (sw * sw)
  have hm0_pos : 0 < m0 := div_pos (Lean.Grind.OrderedRing.mul_pos hden_m0 hu0_pos) hsw2
  refine ⟨m0, hm0_pos, ?_⟩
  have hu_match : (m0 * (sw * sw)) / (2 * alpha * alpha * sv * sv) = u0 := by
    have hsw2_ne := ne_of_gt hsw2; have hden_ne := ne_of_gt hden_m0; dsimp [m0]; fgrind
  obtain ⟨hu_pos, hs_gt_one, hs_eq, _hric, _hdrift⟩ := dimensionless_riccati_scaling ha hsw hsv hlam hm0_pos
  have hgap := steadyStateVar_gap_decomp (b := b) (k := k) ha hsw hsv hlam hm0_pos
  dsimp only at hgap
  let u := (m0 * (sw * sw)) / (2 * alpha * alpha * sv * sv)
  let s := HasRealSqrt.sqrt (alpha * alpha + (m0 * (sw * sw + lam * m0)) / (sv * sv)) / alpha
  have hs_lt_1pu : s < 1 + u := by
    have hu2_pos := Lean.Grind.OrderedRing.mul_pos hu_pos hu_pos
    have h1me2 : 0 < 1 - e * e := by lgrind
    have hpos_sq := Lean.Grind.OrderedRing.mul_pos h1me2 hu2_pos
    have hs_nn : 0 ≤ s := by lgrind
    have h1pu_nn : 0 ≤ 1 + u := by lgrind
    exact lt_of_sq_lt_sq_nonneg hs_nn h1pu_nn (by fgrind)
  have hu0_bound : ((1 - g) * (e * e)) * u0 < g - e * e := by
    have hden_u_ne := ne_of_gt hden_u
    have hid_u0 : (g - e * e) - ((1 - g) * (e * e)) * u0 = u0 := by dsimp [u0]; fgrind
    lgrind
  have hbrack_neg : 2 * (e * e - g) + (1 - g) * e * e * (u + s - 1) < 0 := by
    have hdiff_us : 0 ≤ 2 * u - (u + s - 1) := by lgrind
    have hp := Lean.Grind.OrderedRing.mul_nonneg h1mg_e2_nn hdiff_us
    have hu_bound : ((1 - g) * (e * e)) * u < g - e * e := by
      dsimp [u]; rw [hu_match]; exact hu0_bound
    have hexp_br : -(2 * (e * e - g) + (1 - g) * e * e * (u + s - 1)) =
        2 * ((g - e * e) - ((1 - g) * (e * e)) * u) + ((1 - g) * (e * e)) * (2 * u - (u + s - 1)) := by
      clear hgap hs_eq hs_lt_1pu hu0_bound hu_bound hu_match hm0_pos hu0_pos hden_u he2_lt_g hsq_g he_nonneg hden_m0
      fgrind
    clear hgap hs_eq hs_lt_1pu hu0_bound hu_match hm0_pos hden_m0 ha2 hsv2 hsw2 hg_lt_one hg_pos habk hbk
    lgrind
  have hv0_pos : 0 < V0 alpha sw := div_pos hsw2 (Lean.Grind.OrderedRing.mul_pos h2_pos ha)
  have hden_s : 0 < 2 * (1 + u + s) := by lgrind
  have hpref := div_pos (Lean.Grind.OrderedRing.mul_pos hv0_pos hu_pos) hden_s
  have hneg_br : 0 < -(2 * (e * e - g) + (1 - g) * e * e * (u + s - 1)) := by lgrind
  have hneg_prod := Lean.Grind.OrderedRing.mul_pos hpref hneg_br
  have hneg_id : ((V0 alpha sw * u) / (2 * (1 + u + s))) * (-(2 * (e * e - g) + (1 - g) * e * e * (u + s - 1))) =
      -(((V0 alpha sw * u) / (2 * (1 + u + s))) * (2 * (e * e - g) + (1 - g) * e * e * (u + s - 1))) := by
    clear hbrack_neg hu0_bound hs_lt_1pu hs_eq hu_match hm0_pos hu0_pos hden_u he2_lt_g hsq_g he_nonneg hden_m0
    fgrind
  lgrind

/-- **Theorem 1 (Complete Two-Way Continuum Phase-Transition Characterization over `R`)**. -/
theorem wuwei_phase_transition_iff
    [HasRealSqrt R]
    {alpha b k sw sv lam : R}
    (ha : 0 < alpha) (hb : 0 < b) (hk : 0 < k) (hsw : 0 < sw) (hsv : 0 < sv) (hlam : 0 ≤ lam) :
    (∀ m : R, 0 < m → V0 alpha sw < steadyStateVar alpha b k sw sv lam m) ↔
      HasRealSqrt.sqrt (gammaParam alpha b k) ≤ elsterNumber alpha sw sv lam := by
  constructor
  · intro hall
    by_cases hle : HasRealSqrt.sqrt (gammaParam alpha b k) ≤ elsterNumber alpha sw sv lam
    · exact hle
    · have hlt : elsterNumber alpha sw sv lam < HasRealSqrt.sqrt (gammaParam alpha b k) := by lgrind
      obtain ⟨m0, hm0_pos, hm0_lt⟩ := wuwei_subcritical_exists_beneficial_monitoring ha hb hk hsw hsv hlam hlt
      have hm0_gt := hall m0 hm0_pos; lgrind
  · intro hcrit m hm; exact wuwei_global_strict_optimality ha hb hk hsw hsv hlam hcrit hm

/-- **Aristotelian Multiplicative-Effort Counter-Model over `R`**. -/
theorem aristotelian_effort_strict_optimum
    {alpha b eta k : R} (heta : 0 < eta) (hneq : k ≠ b / eta) :
    2 * alpha + 2 * b * k - eta * k * k <
      2 * alpha + 2 * b * (b / eta) - eta * (b / eta) * (b / eta) := by
  have heta_ne := ne_of_gt heta
  have heta2_ne := mul_ne_zero heta_ne heta_ne
  have hsq_pos : 0 < (k - b / eta) * (k - b / eta) := by
    by_cases hgt : b / eta < k
    · exact Lean.Grind.OrderedRing.mul_pos (sub_pos_of_lt hgt) (sub_pos_of_lt hgt)
    · have hlt : k < b / eta := by lgrind
      have hp := Lean.Grind.OrderedRing.mul_pos (sub_pos_of_lt hlt) (sub_pos_of_lt hlt)
      have hsym : (b / eta - k) * (b / eta - k) = (k - b / eta) * (k - b / eta) := by fgrind
      lgrind
  have hprod := Lean.Grind.OrderedRing.mul_pos heta hsq_pos
  have hid : (2 * alpha + 2 * b * (b / eta) - eta * (b / eta) * (b / eta)) -
      (2 * alpha + 2 * b * k - eta * k * k) = eta * ((k - b / eta) * (k - b / eta)) := by fgrind
  lgrind

/-- **2D Somatic Proxy Kalman Orthogonality over `R`**. -/
theorem kalman_orthogonality_state_variance
    {alpha bk vx c vxh p00 v0 : R}
    (habk : alpha + bk ≠ 0)
    (horth : c - vxh = 0)
    (herr : p00 = vx - 2 * c + vxh)
    (hlyap : alpha * vx + bk * c = alpha * v0) :
    vx = (alpha * v0 + bk * p00) / (alpha + bk) := by
  fgrind

/-- **Theorem 3 Corollary over `R`**. -/
theorem proxy_2d_strictly_beats_wuwei
    {alpha bk vx c vxh p00 v0 : R}
    (ha : 0 < alpha) (hbk : 0 < bk)
    (horth : c - vxh = 0)
    (herr : p00 = vx - 2 * c + vxh)
    (hlyap : alpha * vx + bk * c = alpha * v0)
    (hp00 : p00 < v0) :
    vx < v0 := by
  have habk_pos := add_pos ha hbk
  have habk_ne := ne_of_gt habk_pos
  have hvx := kalman_orthogonality_state_variance habk_ne horth herr hlyap
  have hpos := div_pos (Lean.Grind.OrderedRing.mul_pos hbk (sub_pos_of_lt hp00)) habk_pos
  have hdiff : v0 - vx = (bk * (v0 - p00)) / (alpha + bk) := by
    rw [hvx]; clear horth herr hlyap hvx; fgrind
  lgrind

/-- Continuum `m -> 0+` Parseval derivative of `Var(x_inf; m, tau)` over `R`. -/
def delayedSlopeAtZero [HasRealExpLog R] (alpha b k sw sv lam tau : R) : R :=
  let g := gammaParam alpha b k
  let el2 := (4 * alpha * alpha * sv * sv * lam) / (sw * sw * sw * sw)
  ((sw * sw * sw * sw) / (8 * alpha * alpha * alpha * sv * sv * (2 - g))) *
    ((2 - g) * el2 + g * g - 2 * g * HasRealExpLog.exp (-(alpha * tau)))

/-- Zero-delay collapse of `delayedSlopeAtZero` over `R`, recovering `El^2 - gamma`. -/
theorem delayedSlopeAtZero_zero_delay
    [HasRealExpLog R]
    {alpha b k sw sv lam : R}
    (ha : 0 < alpha) (hb : 0 < b) (hk : 0 < k) (_hsw : 0 < sw) (hsv : 0 < sv) :
    let g := gammaParam alpha b k
    let el2 := (4 * alpha * alpha * sv * sv * lam) / (sw * sw * sw * sw)
    delayedSlopeAtZero alpha b k sw sv lam 0 =
      ((sw * sw * sw * sw) / (8 * alpha * alpha * alpha * sv * sv)) * (el2 - g) := by
  intro g el2
  have h8_pos : (0 : R) < 8 := by lgrind
  have hbk := Lean.Grind.OrderedRing.mul_pos hb hk
  have habk := add_pos ha hbk
  have hg_lt_1 : g < 1 := by
    have h1 := div_pos ha habk; have habk_ne := ne_of_gt habk; dsimp [g, gammaParam]; fgrind
  have hz : -(alpha * (0 : R)) = 0 := by fgrind
  have hexp0 : HasRealExpLog.exp (-(alpha * (0 : R))) = 1 := by rw [hz]; exact HasRealExpLog.exp_zero
  dsimp [delayedSlopeAtZero]; rw [hexp0]
  have h2mg_ne : 2 - g ≠ 0 := by lgrind
  have ha_ne := ne_of_gt ha; have hsv_ne := ne_of_gt hsv; have h8_ne := ne_of_gt h8_pos
  have hden8_ne : 8 * alpha * alpha * alpha * sv * sv ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h8_ne ha_ne) ha_ne) ha_ne) hsv_ne) hsv_ne
  have hden8g_ne : 8 * alpha * alpha * alpha * sv * sv * (2 - g) ≠ 0 := mul_ne_zero hden8_ne h2mg_ne
  clear h8_pos hbk habk hg_lt_1 hz hexp0 ha_ne hsv_ne h8_ne
  fgrind

/-- **Continuum 1D Delayed Window-Slope Sign Characterization over `R`**. -/
theorem delayedSlopeAtZero_neg_iff
    [HasRealExpLog R]
    {alpha b k sw sv lam tau : R}
    (ha : 0 < alpha) (hb : 0 < b) (hk : 0 < k) (hsw : 0 < sw) (hsv : 0 < sv) (hlam : 0 < lam)
    (_hsub : (4 * alpha * alpha * sv * sv * lam) / (sw * sw * sw * sw) < gammaParam alpha b k) :
    let g := gammaParam alpha b k
    let el2 := (4 * alpha * alpha * sv * sv * lam) / (sw * sw * sw * sw)
    delayedSlopeAtZero alpha b k sw sv lam tau < 0 ↔
      alpha * tau < HasRealExpLog.log ((2 * g) / ((2 - g) * el2 + g * g)) := by
  intro g el2
  have h2_pos : (0 : R) < 2 := by lgrind
  have h4_pos : (0 : R) < 4 := by lgrind
  have h8_pos : (0 : R) < 8 := by lgrind
  have hbk := Lean.Grind.OrderedRing.mul_pos hb hk
  have habk := add_pos ha hbk
  have hg_pos : 0 < g := div_pos hbk habk
  have hg_lt_1 : g < 1 := by
    have h1 := div_pos ha habk; have habk_ne := ne_of_gt habk; dsimp [g, gammaParam]; fgrind
  have hsw2 := Lean.Grind.OrderedRing.mul_pos hsw hsw
  have hsw4 : 0 < sw * sw * sw * sw := by
    have hp := Lean.Grind.OrderedRing.mul_pos hsw2 hsw2; fgrind
  have ha2 := Lean.Grind.OrderedRing.mul_pos ha ha
  have ha3 := Lean.Grind.OrderedRing.mul_pos ha2 ha
  have hsv2 := Lean.Grind.OrderedRing.mul_pos hsv hsv
  have hel2_pos : 0 < el2 := by
    have hp := Lean.Grind.OrderedRing.mul_pos
      (Lean.Grind.OrderedRing.mul_pos (Lean.Grind.OrderedRing.mul_pos h4_pos ha2) hsv2) hlam
    have heq : (((4 * (alpha * alpha)) * (sv * sv)) * lam) = 4 * alpha * alpha * sv * sv * lam := by fgrind
    rw [heq] at hp; exact div_pos hp hsw4
  have h2mg : 0 < 2 - g := by lgrind
  have hpref_pos : 0 < (sw * sw * sw * sw) / (8 * alpha * alpha * alpha * sv * sv * (2 - g)) := by
    have hd := Lean.Grind.OrderedRing.mul_pos
      (Lean.Grind.OrderedRing.mul_pos (Lean.Grind.OrderedRing.mul_pos h8_pos ha3) hsv2) h2mg
    have heq : (((8 * (alpha * alpha * alpha)) * (sv * sv)) * (2 - g)) =
        8 * alpha * alpha * alpha * sv * sv * (2 - g) := by fgrind
    rw [heq] at hd; exact div_pos hsw4 hd
  have hnum_att_pos : 0 < (2 - g) * el2 + g * g :=
    add_pos (Lean.Grind.OrderedRing.mul_pos h2mg hel2_pos) (Lean.Grind.OrderedRing.mul_pos hg_pos hg_pos)
  have hratio_pos : 0 < (2 * g) / ((2 - g) * el2 + g * g) :=
    div_pos (Lean.Grind.OrderedRing.mul_pos h2_pos hg_pos) hnum_att_pos
  have hexp_pos : 0 < HasRealExpLog.exp (alpha * tau) := HasRealExpLog.exp_pos (alpha * tau)
  have hexp_neg : HasRealExpLog.exp (-(alpha * tau)) = (HasRealExpLog.exp (alpha * tau))⁻¹ :=
    HasRealExpLog.exp_neg (alpha * tau)
  have hexp_log : HasRealExpLog.exp (HasRealExpLog.log ((2 * g) / ((2 - g) * el2 + g * g))) =
      (2 * g) / ((2 - g) * el2 + g * g) := HasRealExpLog.exp_log hratio_pos
  have hlt_iff : (alpha * tau < HasRealExpLog.log ((2 * g) / ((2 - g) * el2 + g * g))) ↔
      (HasRealExpLog.exp (alpha * tau) < (2 * g) / ((2 - g) * el2 + g * g)) := by
    rw [HasRealExpLog.exp_lt_exp, hexp_log]
  rw [hlt_iff]; dsimp [delayedSlopeAtZero]; rw [hexp_neg]
  let pref := (sw * sw * sw * sw) / (8 * alpha * alpha * alpha * sv * sv * (2 - g))
  let D_att := (2 - g) * el2 + g * g
  let E_at := HasRealExpLog.exp (alpha * tau)
  have hpref_gt : 0 < pref := hpref_pos
  have hD_gt : 0 < D_att := hnum_att_pos
  have hE_gt : 0 < E_at := hexp_pos
  clear hlt_iff hexp_log hexp_neg hexp_pos hratio_pos hnum_att_pos hpref_pos h2mg hel2_pos hsv2 ha3 ha2 hsw4 hsw2 hg_lt_1 hg_pos habk hbk h2_pos h4_pos h8_pos _hsub
  have hD_ne := ne_of_gt hD_gt
  have hE_ne := ne_of_gt hE_gt
  have hE_inv : E_at * E_at⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hE_ne
  have hbr_id : D_att - 2 * g * E_at⁻¹ = (D_att * (E_at - (2 * g) / D_att)) / E_at := by fgrind
  constructor
  · intro hneg
    by_cases hwant : E_at < (2 * g) / D_att
    · exact hwant
    · have hge : 0 ≤ E_at - (2 * g) / D_att := by lgrind
      have hp1 := Lean.Grind.OrderedRing.mul_nonneg (le_of_lt hD_gt) hge
      have hp2 : 0 ≤ (D_att * (E_at - (2 * g) / D_att)) / E_at := by
        by_cases hz : D_att * (E_at - (2 * g) / D_att) = 0
        · rw [hz]; have : (0 : R) / E_at = 0 := by fgrind
          lgrind
        · exact le_of_lt (div_pos (by lgrind) hE_gt)
      have hbr_nn : 0 ≤ D_att - 2 * g * E_at⁻¹ := by lgrind
      have hprod_nn := Lean.Grind.OrderedRing.mul_nonneg (le_of_lt hpref_gt) hbr_nn
      lgrind
  · intro hlt
    have hpos2 := Lean.Grind.OrderedRing.mul_pos hD_gt (sub_pos_of_lt hlt)
    have hpos3 := div_pos hpos2 hE_gt
    have hneg_br : 0 < -(D_att - 2 * g * E_at⁻¹) := by fgrind
    have hprod_pos := Lean.Grind.OrderedRing.mul_pos hpref_gt hneg_br
    fgrind

/-- Horner factorization of `taylor7` over `R` for linear-time rational evaluation. -/
theorem taylor7_eq_horner {x : R} :
    taylor7 x =
      1 + x * (1 + x * ((1 : R) / 2 + x * ((1 : R) / 6 + x * ((1 : R) / 24 +
        x * ((1 : R) / 120 + x * ((1 : R) / 720 + x * ((1 : R) / 5040))))))) := by
  have h2 : (2 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 2)
  have h6 : (6 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 6)
  have h24 : (24 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 24)
  have h120 : (120 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 120)
  have h720 : (720 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 720)
  have h5040 : (5040 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 5040)
  dsimp [taylor7]; fgrind

/-- Exact rational evaluation of `taylor7 (-53899 / 100000)` over `R`. -/
theorem taylor7_eval_neg_53899_100000 :
    taylor7 (-((53899 : R) / 100000)) =
      (98000609081931297548278272844821577567 : R) /
        (168000000000000000000000000000000000000 : R) := by
  rw [taylor7_eq_horner]
  let x : R := -((53899 : R) / 100000)
  have hx_def : -((53899 : R) / 100000) = x := rfl
  rw [hx_def]
  have hs1 : (1 : R) / 720 + x * ((1 : R) / 5040) = (71789 : R) / 56000000 := by
    have : (720 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 720)
    have : (5040 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 5040)
    have : (100000 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 100000)
    have : (56000000 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 56000000)
    dsimp [x]; fgrind
  rw [hs1]; clear hs1
  have hs2 : (1 : R) / 120 + x * ((71789 : R) / 56000000) = (128391934067 : R) / 16800000000000 := by
    have : (120 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 120)
    have : (100000 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 100000)
    have : (56000000 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 56000000)
    have : (16800000000000 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 16800000000000)
    dsimp [x]; fgrind
  rw [hs2]; clear hs2
  have hs3 : (1 : R) / 24 + x * ((128391934067 : R) / 16800000000000) =
      (63079803145722767 : R) / 1680000000000000000 := by
    have : (24 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 24)
    have : (100000 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 100000)
    have : (16800000000000 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 16800000000000)
    have : (1680000000000000000 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 1680000000000000000)
    dsimp [x]; fgrind
  rw [hs3]; clear hs3
  have hs4 : (1 : R) / 6 + x * ((63079803145722767 : R) / 1680000000000000000) =
      (24600061690248688581467 : R) / 168000000000000000000000 := by
    have : (6 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 6)
    have : (100000 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 100000)
    have : (1680000000000000000 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 1680000000000000000)
    have : (168000000000000000000000 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 168000000000000000000000)
    dsimp [x]; fgrind
  rw [hs4]; clear hs4
  have hs5 : (1 : R) / 2 + x * ((24600061690248688581467 : R) / 168000000000000000000000) =
      (7074081274957285934147510167 : R) / 16800000000000000000000000000 := by
    have : (2 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 2)
    have : (100000 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 100000)
    have : (168000000000000000000000 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 168000000000000000000000)
    have : (16800000000000000000000000000 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 16800000000000000000000000000)
    dsimp [x]; fgrind
  rw [hs5]; clear hs5
  have hs6 : (1 : R) + x * ((7074081274957285934147510167 : R) / 16800000000000000000000000000) =
      (1298714093361077245435383349508867 : R) / 1680000000000000000000000000000000 := by
    have : (100000 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 100000)
    have : (16800000000000000000000000000 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 16800000000000000000000000000)
    have : (1680000000000000000000000000000000 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 1680000000000000000000000000000000)
    dsimp [x]; fgrind
  rw [hs6]; clear hs6
  have : (100000 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 100000)
  have : (1680000000000000000000000000000000 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 1680000000000000000000000000000000)
  have : (168000000000000000000000000000000000000 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 168000000000000000000000000000000000000)
  dsimp [x]; fgrind

/-- Exact rational evaluation of `taylor7 (539 / 1000)` over `R`. -/
theorem taylor7_eval_539_1000 :
    taylor7 ((539 : R) / 1000) =
      (137143322014277678527733 : R) / (80000000000000000000000 : R) := by
  rw [taylor7_eq_horner]
  let x : R := (539 : R) / 1000
  have hx_def : (539 : R) / 1000 = x := rfl
  rw [hx_def]
  have hs1 : (1 : R) / 720 + x * ((1 : R) / 5040) = (359 : R) / 240000 := by
    have : (720 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 720)
    have : (5040 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 5040)
    have : (1000 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 1000)
    have : (240000 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 240000)
    dsimp [x]; fgrind
  rw [hs1]; clear hs1
  have hs2 : (1 : R) / 120 + x * ((359 : R) / 240000) = (731167 : R) / 80000000 := by
    have : (120 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 120)
    have : (1000 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 1000)
    have : (240000 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 240000)
    have : (80000000 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 80000000)
    dsimp [x]; fgrind
  rw [hs2]; clear hs2
  have hs3 : (1 : R) / 24 + x * ((731167 : R) / 80000000) = (11182297039 : R) / 240000000000 := by
    have : (24 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 24)
    have : (1000 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 1000)
    have : (80000000 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 80000000)
    have : (240000000000 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 240000000000)
    dsimp [x]; fgrind
  rw [hs3]; clear hs3
  have hs4 : (1 : R) / 6 + x * ((11182297039 : R) / 240000000000) =
      (15342419368007 : R) / 80000000000000 := by
    have : (6 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 6)
    have : (1000 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 1000)
    have : (240000000000 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 240000000000)
    have : (80000000000000 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 80000000000000)
    dsimp [x]; fgrind
  rw [hs4]; clear hs4
  have hs5 : (1 : R) / 2 + x * ((15342419368007 : R) / 80000000000000) =
      (48269564039355773 : R) / 80000000000000000 := by
    have : (2 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 2)
    have : (1000 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 1000)
    have : (80000000000000 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 80000000000000)
    have : (80000000000000000 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 80000000000000000)
    dsimp [x]; fgrind
  rw [hs5]; clear hs5
  have hs6 : (1 : R) + x * ((48269564039355773 : R) / 80000000000000000) =
      (106017295017212761647 : R) / 80000000000000000000 := by
    have : (1000 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 1000)
    have : (80000000000000000 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 80000000000000000)
    have : (80000000000000000000 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 80000000000000000000)
    dsimp [x]; fgrind
  rw [hs6]; clear hs6
  have : (1000 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 1000)
  have : (80000000000000000000 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 80000000000000000000)
  have : (80000000000000000000000 : R) ≠ 0 := ne_of_gt (by lgrind : (0 : R) < 80000000000000000000000)
  dsimp [x]; fgrind

/-- **Certified Continuum Enclosure `53899 / 100000 < log (12 / 7) < 539 / 1000` over `R`**. -/
theorem regime1_ln_12_over_7_enclosure [HasRealExpLog R] :
    (53899 : R) / 100000 < HasRealExpLog.log ((12 : R) / 7) ∧
      HasRealExpLog.log ((12 : R) / 7) < (539 : R) / 1000 := by
  have h7_pos : (0 : R) < 7 := by lgrind
  have h12_pos : (0 : R) < 12 := by lgrind
  have h1k_pos : (0 : R) < 1000 := by lgrind
  have h539_pos : (0 : R) < 539 := by lgrind
  have h53899_pos : (0 : R) < 53899 := by lgrind
  have h100k_pos : (0 : R) < 100000 := by lgrind
  have h12_7_pos : (0 : R) < (12 : R) / 7 := div_pos h12_pos h7_pos
  have hexp_log := HasRealExpLog.exp_log h12_7_pos
  constructor
  · rw [HasRealExpLog.exp_lt_exp, hexp_log]
    have hx1_pos : (0 : R) < (53899 : R) / 100000 := div_pos h53899_pos h100k_pos
    have halt := HasRealExpLog.taylor7_neg_lt_exp_neg hx1_pos
    rw [taylor7_eval_neg_53899_100000, HasRealExpLog.exp_neg] at halt
    have h12_ne := ne_of_gt h12_pos
    have hdenC_pos : (0 : R) < (168000000000000000000000000000000000000 : R) := by lgrind
    have hdenC_ne := ne_of_gt hdenC_pos
    have ha7_diff :
        (98000609081931297548278272844821577567 : R) /
          (168000000000000000000000000000000000000 : R) - (7 : R) / 12 =
        (609081931297548278272844821577567 : R) /
          (168000000000000000000000000000000000000 : R) := by fgrind
    have ha7_pos := div_pos (by lgrind : (0 : R) < 609081931297548278272844821577567) hdenC_pos
    have h712_lt : (7 : R) / 12 < (HasRealExpLog.exp ((53899 : R) / 100000))⁻¹ := by lgrind
    have hexp_pos := HasRealExpLog.exp_pos ((53899 : R) / 100000)
    have hmul_inv := Lean.Grind.Field.mul_inv_cancel (ne_of_gt hexp_pos)
    have hp := Lean.Grind.OrderedRing.mul_pos hexp_pos (sub_pos_of_lt h712_lt)
    have h7_ne := ne_of_gt h7_pos
    have hid_e : HasRealExpLog.exp ((53899 : R) / 100000) *
        ((HasRealExpLog.exp ((53899 : R) / 100000))⁻¹ - (7 : R) / 12) =
        ((7 : R) / 12) * ((12 : R) / 7 - HasRealExpLog.exp ((53899 : R) / 100000)) := by
      clear ha7_diff halt
      fgrind
    by_cases hw : HasRealExpLog.exp ((53899 : R) / 100000) < (12 : R) / 7
    · exact hw
    · have hge : 0 ≤ HasRealExpLog.exp ((53899 : R) / 100000) - (12 : R) / 7 := by lgrind
      have hnp := Lean.Grind.OrderedRing.mul_nonneg (le_of_lt (div_pos h7_pos h12_pos)) hge
      clear ha7_diff halt
      fgrind
  · rw [HasRealExpLog.exp_lt_exp, hexp_log]
    have hx2_pos : (0 : R) < (539 : R) / 1000 := div_pos h539_pos h1k_pos
    have hpos7 := HasRealExpLog.taylor7_lt_exp hx2_pos
    rw [taylor7_eval_539_1000] at hpos7
    have h7_ne := ne_of_gt h7_pos
    have hdenA2_ne : (80000000000000000000000 : R) ≠ 0 :=
      ne_of_gt (by lgrind : (0 : R) < 80000000000000000000000)
    have hdenC2_pos : (0 : R) < (560000000000000000000000 : R) := by lgrind
    have hdenC2_ne := ne_of_gt hdenC2_pos
    have hp7_diff :
        (137143322014277678527733 : R) / (80000000000000000000000 : R) - (12 : R) / 7 =
        (3254099943749694131 : R) / (560000000000000000000000 : R) := by fgrind
    have hp7_pos := div_pos (by lgrind : (0 : R) < 3254099943749694131) hdenC2_pos
    lgrind

/-- **Refutation of the `0.47` Bound over `R`**. -/
theorem regime1_window_strictly_open_at_047 [HasRealExpLog R] :
    (47 : R) / 100 < HasRealExpLog.log ((12 : R) / 7) ∧
      delayedSlopeAtZero (1 : R) 1 3 1 1 (1 / 16) ((47 : R) / 100) < 0 := by
  obtain ⟨hlo, _hhi⟩ := regime1_ln_12_over_7_enclosure (R := R)
  have hone_pos : (0 : R) < 1 := by lgrind
  have h2_pos : (0 : R) < 2 := by lgrind
  have hthree_pos : (0 : R) < 3 := by lgrind
  have h4_pos : (0 : R) < 4 := by lgrind
  have h7_pos : (0 : R) < 7 := by lgrind
  have h14_pos : (0 : R) < 14 := by lgrind
  have h16_pos : (0 : R) < 16 := by lgrind
  have h100_pos : (0 : R) < 100 := by lgrind
  have h6899_pos : (0 : R) < 6899 := by lgrind
  have h100k_pos : (0 : R) < 100000 := by lgrind
  have h100_ne := ne_of_gt h100_pos
  have h100k_ne := ne_of_gt h100k_pos
  have hdiff47 : (53899 : R) / 100000 - (47 : R) / 100 = (6899 : R) / 100000 := by fgrind
  have hdiff47_pos := div_pos h6899_pos h100k_pos
  have h47 : (47 : R) / 100 < HasRealExpLog.log ((12 : R) / 7) := by lgrind
  refine ⟨h47, ?_⟩
  let one : R := 1
  let three : R := 3
  let lam0 : R := (1 : R) / 16
  let tau0 : R := (47 : R) / 100
  have h4_ne := ne_of_gt h4_pos
  have h16_ne := ne_of_gt h16_pos
  have h7_ne := ne_of_gt h7_pos
  have hlam_pos : 0 < lam0 := div_pos hone_pos h16_pos
  have hg3 : gammaParam one one three = (3 : R) / 4 := by
    have h1p3_ne : one + one * three ≠ 0 := by dsimp [one, three]; fgrind
    dsimp [gammaParam, one, three]; fgrind
  have hel2_val : (4 * one * one * one * one * lam0) / (one * one * one * one) = (1 : R) / 4 := by
    have hone4_ne : one * one * one * one ≠ 0 := by dsimp [one]; fgrind
    dsimp [one, lam0]; fgrind
  have hsub_lt : (4 * one * one * one * one * lam0) / (one * one * one * one) < gammaParam one one three := by
    rw [hg3, hel2_val]
    have hdiff_g : (3 : R) / 4 - (1 : R) / 4 = (2 : R) / 4 := by fgrind
    have h24_pos := div_pos h2_pos h4_pos
    lgrind
  have hiff := delayedSlopeAtZero_neg_iff
    (R := R) (tau := tau0) hone_pos hone_pos hthree_pos hone_pos hone_pos hlam_pos hsub_lt
  dsimp only at hiff
  rw [hg3, hel2_val] at hiff
  have hratio : (2 * ((3 : R) / 4)) / ((2 - (3 : R) / 4) * ((1 : R) / 4) + ((3 : R) / 4) * ((3 : R) / 4)) = (12 : R) / 7 := by
    have hden78 : (2 - (3 : R) / 4) * ((1 : R) / 4) + ((3 : R) / 4) * ((3 : R) / 4) = (14 : R) / 16 := by fgrind
    rw [hden78]
    have h14_16_ne : ((14 : R) / 16) ≠ 0 := ne_of_gt (div_pos h14_pos h16_pos)
    fgrind
  rw [hratio] at hiff
  have h1mul : one * tau0 = tau0 := by dsimp [one]; fgrind
  rw [h1mul] at hiff
  exact hiff.mpr h47

/-- Helper: filtering strictly beats uncontrolled open-loop variance in Regime I (`P(m) < (1 + m/16) / 2`)
    for every `m > 0` over `R`. -/
theorem regime1_riccati_lt_openloop
    [HasRealSqrt R] {m : R} (hm : 0 < m) :
    riccatiVar (1 : R) 1 1 (1 / 16) m < (1 + m / 16) / 2 := by
  have h2_pos : (0 : R) < 2 := by lgrind
  have h16_pos : (0 : R) < 16 := by lgrind
  have h32_pos : (0 : R) < 32 := by lgrind
  have h1024_pos : (0 : R) < 1024 := by lgrind
  have h2_ne := ne_of_gt h2_pos
  have h16_ne := ne_of_gt h16_pos
  have h32_ne := ne_of_gt h32_pos
  have h1024_ne := ne_of_gt h1024_pos
  have h11_ne : (1 * 1 : R) ≠ 0 := by fgrind
  let rad : R := 1 * 1 + (m * (1 * 1 + (1 / 16) * m)) / (1 * 1)
  have hm2 := Lean.Grind.OrderedRing.mul_pos hm hm
  have hm2_div16 := div_pos hm2 h16_pos
  have hm2_div32 := div_pos hm2 h32_pos
  have hm_div2 := div_pos hm h2_pos
  have hrad_simp : rad = 1 + m + (m * m) / 16 := by dsimp [rad]; fgrind
  have hrad_nonneg : 0 ≤ rad := by lgrind
  have hsq := HasRealSqrt.sq_sqrt hrad_nonneg
  have hsqrt_nonneg := HasRealSqrt.sqrt_nonneg hrad_nonneg
  let rhs : R := 1 + m / 2 + (m * m) / 32
  have hrhs_nonneg : 0 ≤ rhs := by dsimp [rhs]; lgrind
  have hsq_lt : HasRealSqrt.sqrt rad * HasRealSqrt.sqrt rad < rhs * rhs := by
    rw [hsq, hrad_simp]; dsimp [rhs]
    have hm3 := Lean.Grind.OrderedRing.mul_pos hm2 hm
    have hm4 := Lean.Grind.OrderedRing.mul_pos hm2 hm2
    have hm3_32 := div_pos hm3 h32_pos
    have hm4_1024 := div_pos hm4 h1024_pos
    have hdiff_rhs : (1 + m / 2 + (m * m) / 32) * (1 + m / 2 + (m * m) / 32) - (1 + m + (m * m) / 16) =
        4 * ((m * m) / 16) + (((m * m) * m) / 32) + (((m * m) * (m * m)) / 1024) := by fgrind
    lgrind
  have hlt := lt_of_sq_lt_sq_nonneg hsqrt_nonneg hrhs_nonneg hsq_lt
  have hgap_pos : 0 < (rhs - 1) - (HasRealSqrt.sqrt rad - 1) := by lgrind
  have hdiv_pos := div_pos hgap_pos hm
  have hm_ne := ne_of_gt hm
  have hgap_ric : (1 + m / 16) / 2 - (((1 * 1) / m) * (HasRealSqrt.sqrt rad - 1)) =
      ((rhs - 1) - (HasRealSqrt.sqrt rad - 1)) / m := by dsimp [rhs]; fgrind
  have hric_def : riccatiVar (1 : R) 1 1 (1 / 16) m = ((1 * 1) / m) * (HasRealSqrt.sqrt rad - 1) := rfl
  lgrind

/-- **Part III of the Continuum Global Supremum Proof over `R` (`m > 112 / 95`, `tau ≥ log (12 / 7)`)**. -/
theorem regime1_unbounded_tail_strictly_above_wuwei
    [HasRealSqrt R] [HasRealExpLog R]
    {m tau v_pred vx : R}
    (hm : (112 : R) / 95 < m)
    (htau : HasRealExpLog.log ((12 : R) / 7) ≤ tau)
    (hvpred : 0 ≤ v_pred)
    (hdecomp : vx = v_pred +
      (HasRealExpLog.exp (-tau) * HasRealExpLog.exp (-tau)) * riccatiVar (1 : R) 1 1 (1 / 16) m +
      (1 - HasRealExpLog.exp (-tau) * HasRealExpLog.exp (-tau)) * ((1 + m / 16) / 2)) :
    V0 (1 : R) 1 < vx := by
  have h2_pos : (0 : R) < 2 := by lgrind
  have h7_pos : (0 : R) < 7 := by lgrind
  have h12_pos : (0 : R) < 12 := by lgrind
  have h16_pos : (0 : R) < 16 := by lgrind
  have h32_pos : (0 : R) < 32 := by lgrind
  have h95_pos : (0 : R) < 95 := by lgrind
  have h112_raw : (0 : R) < 112 := by lgrind
  have h144_pos : (0 : R) < 144 := by lgrind
  have h169_pos : (0 : R) < 169 := by lgrind
  have h1024_pos : (0 : R) < 1024 := by lgrind
  have h2_ne := ne_of_gt h2_pos
  have h7_ne := ne_of_gt h7_pos
  have h12_ne := ne_of_gt h12_pos
  have h16_ne := ne_of_gt h16_pos
  have h32_ne := ne_of_gt h32_pos
  have h95_ne := ne_of_gt h95_pos
  have h144_ne := ne_of_gt h144_pos
  have h1024_ne := ne_of_gt h1024_pos
  have h11_ne : (1 * 1 : R) ≠ 0 := by fgrind
  have h112_pos := div_pos h112_raw h95_pos
  have hm_pos : 0 < m := by lgrind
  have hm_ne := ne_of_gt hm_pos
  have hm2 := Lean.Grind.OrderedRing.mul_pos hm_pos hm_pos
  have hP_lt_open := regime1_riccati_lt_openloop hm_pos
  let q : R := HasRealExpLog.exp (-tau)
  have h12_7_pos := div_pos h12_pos h7_pos
  have h7_12_pos := div_pos h7_pos h12_pos
  have hexp_ge : (12 : R) / 7 ≤ HasRealExpLog.exp tau := by
    have hle := (HasRealExpLog.exp_le_exp (x := HasRealExpLog.log ((12 : R) / 7)) (y := tau)).mp htau
    rw [HasRealExpLog.exp_log h12_7_pos] at hle; exact hle
  have hq_le : q ≤ (7 : R) / 12 := by
    dsimp [q]; rw [HasRealExpLog.exp_neg]
    have hexp_pos := HasRealExpLog.exp_pos tau
    have hexp_ne := ne_of_gt hexp_pos
    have hmul_inv := Lean.Grind.Field.mul_inv_cancel hexp_ne
    have hp2 : 0 ≤ ((7 : R) / 12) * ((HasRealExpLog.exp tau - (12 : R) / 7) / HasRealExpLog.exp tau) := by
      by_cases hz : HasRealExpLog.exp tau - (12 : R) / 7 = 0
      · rw [hz]; have : ((7 : R) / 12) * ((0 : R) / HasRealExpLog.exp tau) = 0 := by fgrind
        lgrind
      · exact le_of_lt (Lean.Grind.OrderedRing.mul_pos h7_12_pos (div_pos (by lgrind) hexp_pos))
    have hid_q : (7 : R) / 12 - (HasRealExpLog.exp tau)⁻¹ =
        ((7 : R) / 12) * ((HasRealExpLog.exp tau - (12 : R) / 7) / HasRealExpLog.exp tau) := by fgrind
    lgrind
  have hq_pos := HasRealExpLog.exp_pos (-tau)
  have hq2_le : q * q ≤ (49 : R) / 144 := by
    have hsum_q : 0 ≤ (7 : R) / 12 + q := by lgrind
    have hp := Lean.Grind.OrderedRing.mul_nonneg (sub_nonneg_of_le hq_le) hsum_q; fgrind
  have hvx_ge : (49 : R) / 144 * riccatiVar (1 : R) 1 1 (1 / 16) m +
      (95 : R) / 144 * ((1 + m / 16) / 2) ≤ vx := by
    have hp := Lean.Grind.OrderedRing.mul_nonneg
      (sub_nonneg_of_le hq2_le) (le_of_lt (sub_pos_of_lt hP_lt_open))
    have hid_vx : (q * q) * riccatiVar (1 : R) 1 1 (1 / 16) m +
        (1 - q * q) * ((1 + m / 16) / 2) -
        ((49 : R) / 144 * riccatiVar (1 : R) 1 1 (1 / 16) m +
          (95 : R) / 144 * ((1 + m / 16) / 2)) =
        ((49 : R) / 144 - q * q) * ((1 + m / 16) / 2 - riccatiVar (1 : R) 1 1 (1 / 16) m) := by fgrind
    dsimp [q] at hp hid_vx; lgrind
  let rad : R := 1 * 1 + (m * (1 * 1 + (1 / 16) * m)) / (1 * 1)
  have hm2_16 := div_pos hm2 h16_pos
  have hrad_simp : rad = 1 + m + (m * m) / 16 := by dsimp [rad]; fgrind
  have hrad_gt1 : 1 < rad := by lgrind
  have hrad_nonneg : 0 ≤ rad := by lgrind
  have hsq_rad := HasRealSqrt.sq_sqrt hrad_nonneg
  have hsqrt_nonneg := HasRealSqrt.sqrt_nonneg hrad_nonneg
  have hsqrt_gt1 : 1 < HasRealSqrt.sqrt rad :=
    lt_of_sq_lt_sq_nonneg (by lgrind) hsqrt_nonneg (by rw [hsq_rad]; fgrind)
  let L : R := 49 + ((49 : R) / 2) * m - ((95 : R) / 32) * (m * m)
  have hL_lt : L < 49 * HasRealSqrt.sqrt rad := by
    by_cases hlarge : (12 : R) ≤ m
    · have hsum_m : 0 ≤ (95 : R) * m + 356 := by lgrind
      have hp_large := Lean.Grind.OrderedRing.mul_nonneg (sub_nonneg_of_le hlarge) hsum_m
      have hp_div32 : 0 ≤ ((m - 12) * ((95 : R) * m + 356)) / 32 := by
        by_cases hz : (m - 12) * ((95 : R) * m + 356) = 0
        · rw [hz]; have : (0 : R) / 32 = 0 := by fgrind
          lgrind
        · exact le_of_lt (div_pos (by lgrind) h32_pos)
      have h169 := div_pos h169_pos h2_pos
      have hid_L : -L = ((169 : R) / 2) + ((m - 12) * ((95 : R) * m + 356)) / 32 := by
        dsimp [L]; fgrind
      lgrind
    · by_cases hL_nonneg : 0 ≤ L
      · have h95_lt : 1456 - 95 * m > 0 := by lgrind
        have hp95 := Lean.Grind.OrderedRing.mul_pos h95_pos (sub_pos_of_lt hm)
        have h95_gt : 0 < 95 * m - 112 := by fgrind
        have hp2 := Lean.Grind.OrderedRing.mul_pos hm2 (Lean.Grind.OrderedRing.mul_pos h95_lt h95_gt)
        have hp3 := div_pos hp2 h1024_pos
        have hfac : (49 * HasRealSqrt.sqrt rad) * (49 * HasRealSqrt.sqrt rad) - L * L =
            ((m * m) * ((1456 - 95 * m) * (95 * m - 112))) / 1024 := by
          have hsq49 : (49 * HasRealSqrt.sqrt rad) * (49 * HasRealSqrt.sqrt rad) = 2401 * (1 + m + (m * m) / 16) := by
            rw [← hrad_simp, ← hsq_rad]; fgrind
          rw [hsq49]; dsimp [L]; fgrind
        have h49_nn : 0 ≤ 49 * HasRealSqrt.sqrt rad := by lgrind
        exact lt_of_sq_lt_sq_nonneg hL_nonneg h49_nn (by lgrind)
      · lgrind
  have h144m_pos := Lean.Grind.OrderedRing.mul_pos h144_pos hm_pos
  have h144m_ne := ne_of_gt h144m_pos
  have hdiv_m := div_pos (sub_pos_of_lt hL_lt) h144m_pos
  have htail_id : ((49 : R) / 144 * (((1 * 1) / m) * (HasRealSqrt.sqrt rad - 1)) +
      (95 : R) / 144 * ((1 + m / 16) / 2)) - (1 : R) / 2 =
      (49 * HasRealSqrt.sqrt rad - L) / (144 * m) := by dsimp [L]; fgrind
  have hv0 : V0 (1 : R) 1 = (1 : R) / 2 := by dsimp [V0]; fgrind
  have hric_def : riccatiVar (1 : R) 1 1 (1 / 16) m = ((1 * 1) / m) * (HasRealSqrt.sqrt rad - 1) := rfl
  lgrind

end OrderedFieldCore

end ElsterWuWeiLQG
