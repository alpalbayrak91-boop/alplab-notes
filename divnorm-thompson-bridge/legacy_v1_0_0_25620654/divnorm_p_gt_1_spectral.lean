import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Divisive Normalization in the p > 1 Regime:
# Fixed-Point Jacobian Similarity, Exact n = 1 Global 2-Cycle Threshold, and n = 3 Spectral Witness

Proves with zero `sorryAx`:
1. `jacobian_partial_at_fixed_point`: For any n ≥ 1, b_i > 0, σ_i > 0, V_ij ≥ 0, p > 0 and any
   positive fixed point x* (F(x*) = x*), ∂F_i/∂x_j(x*) = -p · x*_i · A*_{ij} · (x*_j)⁻¹,
   where A*_{ij} = V_{ij} (x*_j)^p / (σ_i + S_i(x*)).
2. `similarity_eigenvalue_iff` & `period_doubling_eigenvalue_iff`:
   DF(x*) = -p D_{x*} A* D_{x*}⁻¹ is similar to -p A*; λ = -1 ∈ spec(DF(x*)) ↔ 1/p ∈ spec(A*).
3. `n1_threshold_iff` & `n1_threshold_p2_recovers`:
   For n = 1 and all p > 1, p · A* ⋚ 1 ↔ b^p · v · (p - 1)^(p + 1) ⋚ p^p · σ^(p + 1),
   recovering b² v = 4 σ³ verbatim at p = 2.
4. `n1_period2_global_iff` & `n1_period2_unique`:
   For n = 1 and all p > 1, the local threshold b^p · v · (p - 1)^(p + 1) > p^p · σ^(p + 1)
   is the EXACT global necessary-and-sufficient condition for the existence (and uniqueness!)
   of a genuine 2-cycle (0 < x₁ < x₂, F(x₁) = x₂, F(x₂) = x₁).
5. `witness_n3_qU_not_necessary`:
   Exact primitive n = 3, p = 2 witness (b = 7, σ = 4, V = J₃, x* = (1,1,1)) where both
   p · q_{U,2} = 294/211 > 1 and p · q_{F(L),2} > 1 fail, yet p · ρ(A*) = 6/7 < 1.
-/

set_option linter.unusedSectionVars false

open scoped BigOperators
open Filter Topology

noncomputable section

namespace DivNormPgt1

lemma sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  have : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.2 (by linarith)
  linarith

lemma hasDerivAt_sinh' (x : ℝ) : HasDerivAt Real.sinh (Real.cosh x) x := by
  have h : Real.sinh = fun t => (Real.exp t - Real.exp (-t)) / 2 := funext Real.sinh_eq
  rw [h]
  have h1 : HasDerivAt (fun t => Real.exp t - Real.exp (-t)) (Real.exp x - Real.exp (-x) * (-1)) x :=
    (Real.hasDerivAt_exp x).sub ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))
  have h2 := h1.div_const 2
  have heq : (Real.exp x - Real.exp (-x) * (-1)) / 2 = Real.cosh x := by rw [Real.cosh_eq]; ring
  rwa [heq] at h2

lemma hasDerivAt_cosh' (x : ℝ) : HasDerivAt Real.cosh (Real.sinh x) x := by
  have h : Real.cosh = fun t => (Real.exp t + Real.exp (-t)) / 2 := funext Real.cosh_eq
  rw [h]
  have h1 : HasDerivAt (fun t => Real.exp t + Real.exp (-t)) (Real.exp x + Real.exp (-x) * (-1)) x :=
    (Real.hasDerivAt_exp x).add ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))
  have h2 := h1.div_const 2
  have heq : (Real.exp x + Real.exp (-x) * (-1)) / 2 = Real.sinh x := by rw [Real.sinh_eq]; ring
  rwa [heq] at h2

/-! ## Section 1: Jacobian Identity and Spectral Similarity (any n ≥ 1, p > 0) -/

def S {n : ℕ} (V : Fin n → Fin n → ℝ) (p : ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ k : Fin n, V i k * (x k) ^ p

def F {n : ℕ} (b σ : Fin n → ℝ) (V : Fin n → Fin n → ℝ) (p : ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  b i / (σ i + S V p x i)

def Astar {n : ℕ} (σ : Fin n → ℝ) (V : Fin n → Fin n → ℝ) (p : ℝ) (x : Fin n → ℝ)
    (i j : Fin n) : ℝ :=
  V i j * (x j) ^ p / (σ i + S V p x i)

/-- Exact partial derivative ∂F_i/∂x_j at any positive fixed point x* equals
    -p · x*_i · A*_{ij} · (x*_j)⁻¹. -/
theorem jacobian_partial_at_fixed_point {n : ℕ}
    (b σ : Fin n → ℝ) (V : Fin n → Fin n → ℝ) (p : ℝ) (x : Fin n → ℝ)
    (hσ : ∀ i, 0 < σ i) (hV : ∀ i j, 0 ≤ V i j)
    (hx : ∀ i, 0 < x i) (hfix : F b σ V p x = x) (i j : Fin n) :
    HasDerivAt (fun t : ℝ => F b σ V p (Function.update x j t) i)
      (-p * x i * Astar σ V p x i j * (x j)⁻¹) (x j) := by
  have hS_nn : 0 ≤ S V p x i := by
    unfold S
    exact Finset.sum_nonneg (fun k _ =>
      mul_nonneg (hV i k) (le_of_lt (Real.rpow_pos_of_pos (hx k) p)))
  have hden_pos : 0 < σ i + S V p x i := by linarith [hσ i]
  have hsum_eq : ∀ t : ℝ, S V p (Function.update x j t) i =
      (∑ k ∈ Finset.univ.erase j, V i k * (x k) ^ p) + V i j * t ^ p := by
    intro t
    unfold S
    rw [← Finset.add_sum_erase Finset.univ (fun k => V i k * (Function.update x j t k) ^ p) (Finset.mem_univ j)]
    rw [Function.update_self, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hS_deriv : HasDerivAt (fun t : ℝ => σ i + S V p (Function.update x j t) i)
      (V i j * (p * (x j) ^ (p - 1))) (x j) := by
    have hfun : (fun t : ℝ => σ i + S V p (Function.update x j t) i) =
        fun t : ℝ => (σ i + ∑ k ∈ Finset.univ.erase j, V i k * (x k) ^ p) + V i j * t ^ p := by
      funext t
      rw [hsum_eq t]
      ring
    rw [hfun]
    have hrpow : HasDerivAt (fun t : ℝ => t ^ p) (p * (x j) ^ (p - 1)) (x j) :=
      Real.hasDerivAt_rpow_const (Or.inl (hx j).ne')
    convert (hasDerivAt_const (x j) (σ i + ∑ k ∈ Finset.univ.erase j, V i k * (x k) ^ p)).add
      (hrpow.const_mul (V i j)) using 1
    ring
  have hS_at : σ i + S V p (Function.update x j (x j)) i = σ i + S V p x i := by
    simp [Function.update_eq_self]
  have hdiv : HasDerivAt (fun t : ℝ => b i / (σ i + S V p (Function.update x j t) i))
      (-(b i) * (V i j * (p * (x j) ^ (p - 1))) / (σ i + S V p x i) ^ 2) (x j) := by
    have hne : σ i + S V p (Function.update x j (x j)) i ≠ 0 := by
      rw [hS_at]; exact hden_pos.ne'
    have h1 := (hasDerivAt_const (x j) (b i)).div hS_deriv hne
    rw [hS_at] at h1
    convert h1 using 1
    ring
  have hfix_i : b i / (σ i + S V p x i) = x i := by
    simpa [F] using congrFun hfix i
  have hrpow_sub : (x j) ^ (p - 1) = (x j) ^ p * (x j)⁻¹ := by
    rw [Real.rpow_sub (hx j), Real.rpow_one, div_eq_mul_inv]
  have hval : -(b i) * (V i j * (p * (x j) ^ (p - 1))) / (σ i + S V p x i) ^ 2 =
      -p * x i * Astar σ V p x i j * (x j)⁻¹ := by
    unfold Astar
    rw [← hfix_i, hrpow_sub]
    field_simp [hden_pos.ne', (hx j).ne']
  unfold F
  rw [hval] at hdiv
  exact hdiv

/-- Similarity of J = -p D_x A D_x⁻¹ and -p A: exact eigenvector/eigenvalue correspondence. -/
theorem similarity_eigenvalue_iff {n : ℕ} (p : ℝ) (hp : p ≠ 0)
    (x : Fin n → ℝ) (hx : ∀ i, x i ≠ 0) (A : Fin n → Fin n → ℝ) (v : Fin n → ℝ) (lam : ℝ) :
    (∀ i, ∑ j : Fin n, (-p * x i * A i j * (x j)⁻¹) * v j = lam * v i) ↔
    (∀ i, ∑ j : Fin n, A i j * (v j / x j) = (-lam / p) * (v i / x i)) := by
  constructor
  · intro h i
    have hi := h i
    have hsum : ∑ j : Fin n, (-p * x i * A i j * (x j)⁻¹) * v j =
        (-p * x i) * ∑ j : Fin n, A i j * (v j / x j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [div_eq_mul_inv]
      ring
    rw [hsum] at hi
    have hne : -p * x i ≠ 0 := mul_ne_zero (neg_ne_zero.2 hp) (hx i)
    have h1 : (∑ j : Fin n, A i j * (v j / x j)) = (lam * v i) / (-p * x i) :=
      eq_div_of_mul_eq hne (by linarith)
    rw [h1]
    field_simp [hp, hx i]
  · intro h i
    have hi := h i
    have hsum : ∑ j : Fin n, (-p * x i * A i j * (x j)⁻¹) * v j =
        (-p * x i) * ∑ j : Fin n, A i j * (v j / x j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [div_eq_mul_inv]
      ring
    rw [hsum, hi]
    field_simp [hp, hx i]

/-- Local period-doubling eigenvalue λ = -1 of DF(x*) iff 1/p is an eigenvalue of A*. -/
theorem period_doubling_eigenvalue_iff {n : ℕ} (p : ℝ) (hp : p ≠ 0)
    (x : Fin n → ℝ) (hx : ∀ i, x i ≠ 0) (A : Fin n → Fin n → ℝ) (v : Fin n → ℝ) :
    (∀ i, ∑ j : Fin n, (-p * x i * A i j * (x j)⁻¹) * v j = (-1) * v i) ↔
    (∀ i, ∑ j : Fin n, A i j * (v j / x j) = (1 / p) * (v i / x i)) := by
  simpa using similarity_eigenvalue_iff p hp x hx A v (-1)

/-! ## Section 2: Exact n = 1 Threshold for all p > 1 and p = 2 Recovery -/

def F1 (b σ v p x : ℝ) : ℝ := b / (σ + v * x ^ p)

/-- Closed-form equivalence of local stability p·A* ⋚ 1 with b^p · v · (p-1)^(p+1) ⋚ p^p · σ^(p+1). -/
theorem n1_threshold_iff {b σ v p xs : ℝ}
    (hb : 0 < b) (hσ : 0 < σ) (hv : 0 < v) (hp : 1 < p)
    (hxs : 0 < xs) (hfix : F1 b σ v p xs = xs) :
    let A := v * xs ^ p / (σ + v * xs ^ p)
    (p * A < 1 ↔ b ^ p * v * (p - 1) ^ (p + 1) < p ^ p * σ ^ (p + 1)) ∧
    (p * A = 1 ↔ b ^ p * v * (p - 1) ^ (p + 1) = p ^ p * σ ^ (p + 1)) ∧
    (1 < p * A ↔ p ^ p * σ ^ (p + 1) < b ^ p * v * (p - 1) ^ (p + 1)) := by
  intro A
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have hden_pos : 0 < σ + v * xs ^ p := by
    have : 0 < v * xs ^ p := mul_pos hv (Real.rpow_pos_of_pos hxs p)
    linarith
  have hb_eq : b = xs * (σ + v * xs ^ p) := by
    unfold F1 at hfix
    have := (div_eq_iff hden_pos.ne').1 hfix
    linarith
  set xc := (σ / ((p - 1) * v)) ^ (1 / p)
  have hxc_pos : 0 < xc := Real.rpow_pos_of_pos (div_pos hσ (mul_pos hp1_pos hv)) (1 / p)
  have hxc_pow : xc ^ p = σ / ((p - 1) * v) := by
    dsimp only [xc]
    rw [← Real.rpow_mul (le_of_lt (div_pos hσ (mul_pos hp1_pos hv)))]
    simp [hp_pos.ne']
  have hg_mono : ∀ {x y : ℝ}, 0 < x → 0 < y →
      (x < y ↔ x * (σ + v * x ^ p) < y * (σ + v * y ^ p)) := by
    intro x y hx hy
    constructor
    · intro hxy
      have hpow : x ^ p < y ^ p := Real.rpow_lt_rpow (le_of_lt hx) hxy hp_pos
      have h1 : σ + v * x ^ p < σ + v * y ^ p := by nlinarith
      have hpos : 0 < σ + v * x ^ p := by linarith [mul_pos hv (Real.rpow_pos_of_pos hx p)]
      nlinarith
    · intro hlt
      by_contra h
      have hyx : y ≤ x := not_lt.mp h
      have hpow : y ^ p ≤ x ^ p := Real.rpow_le_rpow (le_of_lt hy) hyx (le_of_lt hp_pos)
      have hpos : 0 < σ + v * y ^ p := by linarith [mul_pos hv (Real.rpow_pos_of_pos hy p)]
      have h1 : σ + v * y ^ p ≤ σ + v * x ^ p := by nlinarith
      nlinarith
  have hgc : xc * (σ + v * xc ^ p) = (p * σ / (p - 1)) * xc := by
    rw [hxc_pow]
    have : σ + v * (σ / ((p - 1) * v)) = p * σ / (p - 1) := by
      field_simp [hp1_pos.ne', hv.ne']
      ring
    rw [this]
    ring
  have hgc_pow : (xc * (σ + v * xc ^ p)) ^ p * v * (p - 1) ^ (p + 1) = p ^ p * σ ^ (p + 1) := by
    rw [hgc, Real.mul_rpow (le_of_lt (div_pos (mul_pos hp_pos hσ) hp1_pos)) (le_of_lt hxc_pos),
      hxc_pow, Real.div_rpow (le_of_lt (mul_pos hp_pos hσ)) (le_of_lt hp1_pos),
      Real.mul_rpow (le_of_lt hp_pos) (le_of_lt hσ),
      Real.rpow_add hp1_pos, Real.rpow_one, Real.rpow_add hσ, Real.rpow_one]
    have h1 : (p - 1) ^ p ≠ 0 := (Real.rpow_pos_of_pos hp1_pos p).ne'
    field_simp [h1, hp1_pos.ne', hv.ne']
  have hcoeff_pos : 0 < v * (p - 1) ^ (p + 1) :=
    mul_pos hv (Real.rpow_pos_of_pos hp1_pos (p + 1))
  have hA_lt : p * A < 1 ↔ xs < xc := by
    dsimp only [A]
    rw [show p * (v * xs ^ p / (σ + v * xs ^ p)) = (p * v * xs ^ p) / (σ + v * xs ^ p) by ring]
    rw [div_lt_one hden_pos]
    constructor
    · intro h
      have h1 : xs ^ p < xc ^ p := by
        rw [hxc_pow, lt_div_iff₀ (mul_pos hp1_pos hv)]
        nlinarith
      by_contra hle
      have : xc ^ p ≤ xs ^ p := Real.rpow_le_rpow (le_of_lt hxc_pos) (not_lt.mp hle) (le_of_lt hp_pos)
      linarith
    · intro h
      have h1 : xs ^ p < xc ^ p := Real.rpow_lt_rpow (le_of_lt hxs) h hp_pos
      rw [hxc_pow, lt_div_iff₀ (mul_pos hp1_pos hv)] at h1
      nlinarith
  have hA_gt : 1 < p * A ↔ xc < xs := by
    dsimp only [A]
    rw [show p * (v * xs ^ p / (σ + v * xs ^ p)) = (p * v * xs ^ p) / (σ + v * xs ^ p) by ring]
    rw [one_lt_div hden_pos]
    constructor
    · intro h
      have h1 : xc ^ p < xs ^ p := by
        rw [hxc_pow, div_lt_iff₀ (mul_pos hp1_pos hv)]
        nlinarith
      by_contra hle
      have : xs ^ p ≤ xc ^ p := Real.rpow_le_rpow (le_of_lt hxs) (not_lt.mp hle) (le_of_lt hp_pos)
      linarith
    · intro h
      have h1 : xc ^ p < xs ^ p := Real.rpow_lt_rpow (le_of_lt hxc_pos) h hp_pos
      rw [hxc_pow, div_lt_iff₀ (mul_pos hp1_pos hv)] at h1
      nlinarith
  have hb_lt : xs < xc ↔ b ^ p * v * (p - 1) ^ (p + 1) < p ^ p * σ ^ (p + 1) := by
    rw [hg_mono hxs hxc_pos, ← hb_eq, ← hgc_pow]
    have hgc_pos : 0 < xc * (σ + v * xc ^ p) := by
      rw [hgc]; exact mul_pos (div_pos (mul_pos hp_pos hσ) hp1_pos) hxc_pos
    constructor
    · intro h
      have hp1 := Real.rpow_lt_rpow (le_of_lt hb) h hp_pos
      nlinarith
    · intro h
      have hp1 : b ^ p < (xc * (σ + v * xc ^ p)) ^ p := by nlinarith
      by_contra hle
      have : (xc * (σ + v * xc ^ p)) ^ p ≤ b ^ p :=
        Real.rpow_le_rpow (le_of_lt hgc_pos) (not_lt.mp hle) (le_of_lt hp_pos)
      linarith
  have hb_gt : xc < xs ↔ p ^ p * σ ^ (p + 1) < b ^ p * v * (p - 1) ^ (p + 1) := by
    rw [hg_mono hxc_pos hxs, ← hb_eq, ← hgc_pow]
    have hgc_pos : 0 < xc * (σ + v * xc ^ p) := by
      rw [hgc]; exact mul_pos (div_pos (mul_pos hp_pos hσ) hp1_pos) hxc_pos
    constructor
    · intro h
      have hp1 := Real.rpow_lt_rpow (le_of_lt hgc_pos) h hp_pos
      nlinarith
    · intro h
      have hp1 : (xc * (σ + v * xc ^ p)) ^ p < b ^ p := by nlinarith
      by_contra hle
      have : b ^ p ≤ (xc * (σ + v * xc ^ p)) ^ p :=
        Real.rpow_le_rpow (le_of_lt hb) (not_lt.mp hle) (le_of_lt hp_pos)
      linarith
  refine ⟨hA_lt.trans hb_lt, ?_, hA_gt.trans hb_gt⟩
  constructor
  · intro heq
    have h1 : ¬ p * A < 1 := by linarith
    have h2 : ¬ 1 < p * A := by linarith
    have h3 := mt (hA_lt.trans hb_lt).2 h1
    have h4 := mt (hA_gt.trans hb_gt).2 h2
    linarith
  · intro heq
    have h1 : ¬ b ^ p * v * (p - 1) ^ (p + 1) < p ^ p * σ ^ (p + 1) := by linarith
    have h2 : ¬ p ^ p * σ ^ (p + 1) < b ^ p * v * (p - 1) ^ (p + 1) := by linarith
    have h3 := mt (hA_lt.trans hb_lt).1 h1
    have h4 := mt (hA_gt.trans hb_gt).1 h2
    linarith

/-- At p = 2, the general threshold recovers b² · v = 4 · σ³ verbatim. -/
theorem n1_threshold_p2_recovers (b σ v : ℝ) :
    b ^ (2 : ℝ) * v * ((2 : ℝ) - 1) ^ ((2 : ℝ) + 1) = (2 : ℝ) ^ (2 : ℝ) * σ ^ ((2 : ℝ) + 1) ↔
    b ^ 2 * v = 4 * σ ^ 3 := by
  have h1 : ((2 : ℝ) - 1) ^ ((2 : ℝ) + 1) = 1 := by norm_num
  have h2 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
  have hb2 : b ^ (2 : ℝ) = b ^ 2 := by exact_mod_cast Real.rpow_natCast b 2
  have hs3 : σ ^ ((2 : ℝ) + 1) = σ ^ 3 := by
    rw [show (2 : ℝ) + 1 = (3 : ℕ) by norm_num, Real.rpow_natCast]
  rw [h1, h2, hb2, hs3, mul_one]

/-! ## Section 3: Exact Global 2-Cycle IFF and Uniqueness for n = 1, all p > 1 -/

def Phi (p w : ℝ) : ℝ :=
  Real.sinh w * (Real.sinh (p * w)) ^ p / (Real.sinh ((p - 1) * w)) ^ (p + 1)

lemma sinh_div_strictMono_ineq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a + b) * Real.sinh a < a * Real.sinh (a + b) := by
  have hpos_g : ∀ t : ℝ, 0 < t → 0 < t * Real.cosh t - Real.sinh t := by
    intro t ht
    let g : ℝ → ℝ := fun u => u * Real.cosh u - Real.sinh u
    have hg_deriv : ∀ u : ℝ, HasDerivAt g (u * Real.sinh u) u := by
      intro u
      have h2 : HasDerivAt g (1 * Real.cosh u + u * Real.sinh u - Real.cosh u) u :=
        ((hasDerivAt_id u).mul (hasDerivAt_cosh' u)).sub (hasDerivAt_sinh' u)
      have heq : 1 * Real.cosh u + u * Real.sinh u - Real.cosh u = u * Real.sinh u := by ring
      rwa [heq] at h2
    have hg_cont : Continuous g :=
      continuous_iff_continuousAt.2 (fun u => (hg_deriv u).continuousAt)
    obtain ⟨c, ⟨hc0, _⟩, hc⟩ := exists_hasDerivAt_eq_slope g (fun u => u * Real.sinh u) ht
      hg_cont.continuousOn (fun u _ => hg_deriv u)
    have hg0 : g 0 = 0 := by simp [g]
    have hcs : 0 < c * Real.sinh c := mul_pos hc0 (sinh_pos_of_pos hc0)
    have hgt : g t = (c * Real.sinh c) * t := by
      rw [hg0, sub_zero, sub_zero] at hc
      field_simp [ht.ne'] at hc ⊢
      linarith
    have : 0 < g t := by rw [hgt]; exact mul_pos hcs ht
    exact this
  let f : ℝ → ℝ := fun t => Real.sinh t / t
  have hf_deriv : ∀ t ∈ Set.Ioo a (a + b),
      HasDerivAt f ((t * Real.cosh t - Real.sinh t) / t ^ 2) t := by
    intro t ht
    have ht0 : 0 < t := lt_trans ha ht.1
    have h1 : HasDerivAt f ((Real.cosh t * t - Real.sinh t * 1) / t ^ 2) t :=
      (hasDerivAt_sinh' t).div (hasDerivAt_id t) ht0.ne'
    have heq : (Real.cosh t * t - Real.sinh t * 1) / t ^ 2 = (t * Real.cosh t - Real.sinh t) / t ^ 2 := by ring
    rwa [heq] at h1
  have hf_cont : ContinuousOn f (Set.Icc a (a + b)) := by
    apply ContinuousOn.div Real.continuous_sinh.continuousOn continuousOn_id
    intro t ht
    exact (lt_of_lt_of_le ha ht.1).ne'
  obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope f
    (fun t => (t * Real.cosh t - Real.sinh t) / t ^ 2) (by linarith) hf_cont hf_deriv
  have hc_pos : 0 < c := lt_trans ha hc_mem.1
  have hslope_pos : 0 < (c * Real.cosh c - Real.sinh c) / c ^ 2 :=
    div_pos (hpos_g c hc_pos) (sq_pos_of_pos hc_pos)
  have hflt : f a < f (a + b) := by
    have hsub : 0 < (a + b) - a := by linarith
    have : 0 < (f (a + b) - f a) / ((a + b) - a) := by linarith
    have : 0 < f (a + b) - f a := (div_pos_iff_of_pos_right hsub).1 this
    linarith
  dsimp only [f] at hflt
  rw [div_lt_div_iff₀ ha (by linarith)] at hflt
  linarith

lemma Phi_pos {p w : ℝ} (hp : 1 < p) (hw : 0 < w) : 0 < Phi p w := by
  unfold Phi
  have h1 : 0 < Real.sinh w := sinh_pos_of_pos hw
  have h2 : 0 < Real.sinh (p * w) := sinh_pos_of_pos (mul_pos (by linarith) hw)
  have h3 : 0 < Real.sinh ((p - 1) * w) := sinh_pos_of_pos (mul_pos (by linarith) hw)
  exact div_pos (mul_pos h1 (Real.rpow_pos_of_pos h2 p)) (Real.rpow_pos_of_pos h3 (p + 1))

lemma Phi_strictMono {p : ℝ} (hp : 1 < p) : StrictMonoOn (Phi p) (Set.Ioi 0) := by
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  let L : ℝ → ℝ := fun w => Real.log (Phi p w)
  have hL_eq : ∀ w ∈ Set.Ioi (0 : ℝ), L w =
      Real.log (Real.sinh w) + p * Real.log (Real.sinh (p * w)) -
        (p + 1) * Real.log (Real.sinh ((p - 1) * w)) := by
    intro w hw
    have h1 : 0 < Real.sinh w := sinh_pos_of_pos hw
    have h2 : 0 < Real.sinh (p * w) := sinh_pos_of_pos (mul_pos hp_pos hw)
    have h3 : 0 < Real.sinh ((p - 1) * w) := sinh_pos_of_pos (mul_pos hp1_pos hw)
    dsimp only [L, Phi]
    rw [Real.log_div (mul_pos h1 (Real.rpow_pos_of_pos h2 p)).ne' (Real.rpow_pos_of_pos h3 (p + 1)).ne',
      Real.log_mul h1.ne' (Real.rpow_pos_of_pos h2 p).ne',
      Real.log_rpow h2, Real.log_rpow h3]
  have hL_deriv : ∀ w ∈ Set.Ioi (0 : ℝ),
      HasDerivAt L
        (Real.cosh w / Real.sinh w +
          p ^ 2 * (Real.cosh (p * w) / Real.sinh (p * w)) -
          (p ^ 2 - 1) * (Real.cosh ((p - 1) * w) / Real.sinh ((p - 1) * w))) w := by
    intro w hw
    have h1 : 0 < Real.sinh w := sinh_pos_of_pos hw
    have h2 : 0 < Real.sinh (p * w) := sinh_pos_of_pos (mul_pos hp_pos hw)
    have h3 : 0 < Real.sinh ((p - 1) * w) := sinh_pos_of_pos (mul_pos hp1_pos hw)
    have hd1 : HasDerivAt (fun t => Real.log (Real.sinh t)) (Real.cosh w / Real.sinh w) w :=
      (hasDerivAt_sinh' w).log h1.ne'
    have hd2 : HasDerivAt (fun t => p * Real.log (Real.sinh (p * t)))
        (p ^ 2 * (Real.cosh (p * w) / Real.sinh (p * w))) w := by
      have ha : HasDerivAt (fun t => p * t) p w := by simpa using (hasDerivAt_id w).const_mul p
      have hb : HasDerivAt (fun t => Real.sinh (p * t)) (Real.cosh (p * w) * p) w :=
        (hasDerivAt_sinh' (p * w)).comp w ha
      have hc := (hb.log h2.ne').const_mul p
      convert hc using 1
      ring
    have hd3 : HasDerivAt (fun t => (p + 1) * Real.log (Real.sinh ((p - 1) * t)))
        ((p ^ 2 - 1) * (Real.cosh ((p - 1) * w) / Real.sinh ((p - 1) * w))) w := by
      have ha : HasDerivAt (fun t => (p - 1) * t) (p - 1) w := by
        simpa using (hasDerivAt_id w).const_mul (p - 1)
      have hb : HasDerivAt (fun t => Real.sinh ((p - 1) * t)) (Real.cosh ((p - 1) * w) * (p - 1)) w :=
        (hasDerivAt_sinh' ((p - 1) * w)).comp w ha
      have hc := (hb.log h3.ne').const_mul (p + 1)
      convert hc using 1
      ring
    have hcomb := (hd1.add hd2).sub hd3
    have hev : L =ᶠ[nhds w] (fun t => Real.log (Real.sinh t) + p * Real.log (Real.sinh (p * t)) -
        (p + 1) * Real.log (Real.sinh ((p - 1) * t))) := by
      filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < w from hw)] with t ht
      exact hL_eq t ht
    exact hcomb.congr_of_eventuallyEq hev
  have hderiv_pos : ∀ w ∈ Set.Ioi (0 : ℝ),
      0 < Real.cosh w / Real.sinh w +
          p ^ 2 * (Real.cosh (p * w) / Real.sinh (p * w)) -
          (p ^ 2 - 1) * (Real.cosh ((p - 1) * w) / Real.sinh ((p - 1) * w)) := by
    intro w hw
    set a := w
    set b := (p - 1) * w
    have ha : 0 < a := hw
    have hb : 0 < b := mul_pos hp1_pos hw
    have hab : a + b = p * w := by dsimp only [a, b]; ring
    have hsa : 0 < Real.sinh a := sinh_pos_of_pos ha
    have hsb : 0 < Real.sinh b := sinh_pos_of_pos hb
    have hsab : 0 < Real.sinh (a + b) := sinh_pos_of_pos (by linarith)
    set X := Real.cosh a / Real.sinh a
    set Y := Real.cosh b / Real.sinh b
    have hX_pos : 0 < X := div_pos (Real.cosh_pos a) hsa
    have hY_pos : 0 < Y := div_pos (Real.cosh_pos b) hsb
    have hXY_pos : 0 < X + Y := by linarith
    have hcoth_add : Real.cosh (a + b) / Real.sinh (a + b) = (X * Y + 1) / (X + Y) := by
      rw [Real.cosh_add, Real.sinh_add]
      dsimp only [X, Y]
      have hden_ne : Real.cosh a * Real.sinh b + Real.sinh a * Real.cosh b ≠ 0 := by
        have h1 : 0 < Real.cosh a * Real.sinh b := mul_pos (Real.cosh_pos a) hsb
        have h2 : 0 < Real.sinh a * Real.cosh b := mul_pos hsa (Real.cosh_pos b)
        linarith
      field_simp [hsa.ne', hsb.ne', hden_ne]
      ring
    have hY2 : Y ^ 2 - 1 = 1 / (Real.sinh b) ^ 2 := by
      dsimp only [Y]
      have hch : Real.cosh b ^ 2 - Real.sinh b ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq b
      field_simp [hsb.ne']
      linarith
    have hident : a ^ 2 * (X + p ^ 2 * ((X * Y + 1) / (X + Y)) - (p ^ 2 - 1) * Y) =
        (a ^ 2 * (X + Y) ^ 2 - (a + b) ^ 2 * (Y ^ 2 - 1)) / (X + Y) := by
      have hp_eq : a + b = p * a := by dsimp only [a, b]; ring
      rw [hp_eq]
      field_simp [hXY_pos.ne']
      ring
    have hineq : (a + b) / Real.sinh b < a * (X + Y) := by
      have h1 := sinh_div_strictMono_ineq ha hb
      have h2 : a * (X + Y) = a * Real.sinh (a + b) / (Real.sinh a * Real.sinh b) := by
        dsimp only [X, Y]
        rw [Real.sinh_add]
        field_simp [hsa.ne', hsb.ne']
        ring
      rw [h2, div_lt_div_iff₀ hsb (mul_pos hsa hsb)]
      have : (a + b) * (Real.sinh a * Real.sinh b) = ((a + b) * Real.sinh a) * Real.sinh b := by ring
      nlinarith
    have hnum_pos : 0 < a ^ 2 * (X + Y) ^ 2 - (a + b) ^ 2 * (Y ^ 2 - 1) := by
      rw [hY2]
      have hsq : ((a + b) / Real.sinh b) ^ 2 < (a * (X + Y)) ^ 2 :=
        sq_lt_sq' (by linarith [div_pos (by linarith : 0 < a + b) hsb, mul_pos ha hXY_pos]) hineq
      have hsq1 : ((a + b) / Real.sinh b) ^ 2 = (a + b) ^ 2 * (1 / (Real.sinh b) ^ 2) := by ring
      have hsq2 : (a * (X + Y)) ^ 2 = a ^ 2 * (X + Y) ^ 2 := by ring
      linarith
    have hprod_pos : 0 < a ^ 2 * (X + p ^ 2 * ((X * Y + 1) / (X + Y)) - (p ^ 2 - 1) * Y) := by
      rw [hident]
      exact div_pos hnum_pos hXY_pos
    have hfin : 0 < X + p ^ 2 * ((X * Y + 1) / (X + Y)) - (p ^ 2 - 1) * Y :=
      pos_of_mul_pos_right hprod_pos (le_of_lt (sq_pos_of_pos ha))
    rw [← hab, hcoth_add]
    exact hfin
  have hL_mono : StrictMonoOn L (Set.Ioi 0) := by
    intro w1 hw1 w2 hw2 hlt
    have hcont : ContinuousOn L (Set.Icc w1 w2) := fun t ht =>
      (hL_deriv t (show (0 : ℝ) < t from lt_of_lt_of_le hw1 ht.1)).continuousAt.continuousWithinAt
    obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope L _ hlt hcont
      (fun t ht => hL_deriv t (show (0 : ℝ) < t from lt_trans hw1 ht.1))
    have hd := hderiv_pos c (show (0 : ℝ) < c from lt_trans hw1 hc_mem.1)
    have hsub : 0 < w2 - w1 := sub_pos.2 hlt
    have : 0 < (L w2 - L w1) / (w2 - w1) := by linarith
    have : 0 < L w2 - L w1 := (div_pos_iff_of_pos_right hsub).1 this
    linarith
  intro w1 hw1 w2 hw2 hlt
  have h1 := hL_mono hw1 hw2 hlt
  have h2 := Real.exp_lt_exp.2 h1
  rwa [Real.exp_log (Phi_pos hp hw1), Real.exp_log (Phi_pos hp hw2)] at h2

lemma sinh_div_tendsto_one (c : ℝ) (hc : c ≠ 0) :
    Tendsto (fun w : ℝ => Real.sinh (c * w) / (c * w)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hd : HasDerivAt (fun t : ℝ => Real.sinh t) 1 0 := by simpa using hasDerivAt_sinh' 0
  have hslope : Tendsto (fun t : ℝ => Real.sinh t / t) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    rw [hasDerivAt_iff_tendsto_slope] at hd
    exact hd.congr (fun t => by simp [slope_def_field, Real.sinh_zero])
  have hlin : Tendsto (fun w : ℝ => c * w) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 {0}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall (fun w hw => mul_ne_zero hc (ne_of_gt hw))⟩
    have h : ContinuousWithinAt (fun w : ℝ => c * w) (Set.Ioi 0) 0 :=
      (continuous_const.mul continuous_id).continuousWithinAt
    simpa [ContinuousWithinAt] using h
  exact hslope.comp hlin

lemma Phi_tendsto_zero {p : ℝ} (hp : 1 < p) :
    Tendsto (Phi p) (nhdsWithin 0 (Set.Ioi 0)) (nhds (p ^ p / (p - 1) ^ (p + 1))) := by
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  let g : ℝ → ℝ := fun w =>
    (p ^ p / (p - 1) ^ (p + 1)) * (Real.sinh w / w) *
      (Real.sinh (p * w) / (p * w)) ^ p / (Real.sinh ((p - 1) * w) / ((p - 1) * w)) ^ (p + 1)
  have heq : Phi p =ᶠ[nhdsWithin 0 (Set.Ioi 0)] g := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw_pos : 0 < w := hw
    have hpw : 0 < p * w := mul_pos hp_pos hw_pos
    have hp1w : 0 < (p - 1) * w := mul_pos hp1_pos hw_pos
    have hs2 : 0 < Real.sinh (p * w) := sinh_pos_of_pos (mul_pos hp_pos hw_pos)
    have hs3 : 0 < Real.sinh ((p - 1) * w) := sinh_pos_of_pos hp1w
    dsimp only [Phi, g]
    rw [Real.div_rpow (le_of_lt hs2) (le_of_lt hpw),
      Real.div_rpow (le_of_lt hs3) (le_of_lt hp1w),
      Real.mul_rpow (le_of_lt hp_pos) (le_of_lt hw_pos),
      Real.mul_rpow (le_of_lt hp1_pos) (le_of_lt hw_pos),
      Real.rpow_add hw_pos, Real.rpow_one]
    have hne1 : w ^ p ≠ 0 := (Real.rpow_pos_of_pos hw_pos p).ne'
    have hne2 : p ^ p ≠ 0 := (Real.rpow_pos_of_pos hp_pos p).ne'
    have hne3 : (p - 1) ^ (p + 1) ≠ 0 := (Real.rpow_pos_of_pos hp1_pos (p + 1)).ne'
    have hne4 : Real.sinh ((p - 1) * w) ^ (p + 1) ≠ 0 := (Real.rpow_pos_of_pos hs3 (p + 1)).ne'
    field_simp [hw_pos.ne', hne1, hne2, hne3, hne4]
  have h1 : Tendsto (fun w : ℝ => Real.sinh w / w) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa using sinh_div_tendsto_one 1 one_ne_zero
  have h2 : Tendsto (fun w : ℝ => (Real.sinh (p * w) / (p * w)) ^ p) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 ^ p)) :=
    (sinh_div_tendsto_one p hp_pos.ne').rpow_const (Or.inl one_ne_zero)
  have h3 : Tendsto (fun w : ℝ => (Real.sinh ((p - 1) * w) / ((p - 1) * w)) ^ (p + 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 ^ (p + 1))) :=
    (sinh_div_tendsto_one (p - 1) hp1_pos.ne').rpow_const (Or.inl one_ne_zero)
  have hg : Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds (p ^ p / (p - 1) ^ (p + 1))) := by
    have hnum := ((tendsto_const_nhds (x := p ^ p / (p - 1) ^ (p + 1))).mul h1).mul h2
    have hdiv := hnum.div h3 (by simp)
    have hdiv' : Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds ((p ^ p / (p - 1) ^ (p + 1) * 1 * 1 ^ p) / 1 ^ (p + 1))) := hdiv
    simpa only [Real.one_rpow, mul_one, div_one] using hdiv' 
  exact hg.congr' heq.symm

lemma Phi_gt_threshold {p w : ℝ} (hp : 1 < p) (hw : 0 < w) :
    p ^ p / (p - 1) ^ (p + 1) < Phi p w := by
  have hmono := Phi_strictMono hp
  have hw2 : 0 < w / 2 := by linarith
  have hlt : Phi p (w / 2) < Phi p w := hmono hw2 hw (half_lt_self hw)
  have hle : p ^ p / (p - 1) ^ (p + 1) ≤ Phi p (w / 2) := by
    have ht := Phi_tendsto_zero hp
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT hw2] with u hu
    exact le_of_lt (hmono hu.1 hw2 hu.2)
  linarith

lemma Phi_tendsto_atTop {p : ℝ} (hp : 1 < p) :
    Tendsto (Phi p) atTop atTop := by
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have hsinh_ge : ∀ z : ℝ, 1 ≤ z → Real.exp z / 4 ≤ Real.sinh z := by
    intro z hz
    rw [Real.sinh_eq]
    have h1 : Real.exp (-z) ≤ Real.exp z / 2 := by
      have : Real.exp (2 * z) ≥ 2 := by
        have := Real.add_one_le_exp (2 * z)
        linarith
      have hmul : Real.exp (-z) * Real.exp (2 * z) = Real.exp z := by
        rw [← Real.exp_add]; ring_nf
      nlinarith [Real.exp_pos (-z)]
    linarith
  have hsinh_le : ∀ z : ℝ, 0 < z → Real.sinh z ≤ Real.exp z / 2 := by
    intro z _
    rw [Real.sinh_eq]
    linarith [Real.exp_pos (-z)]
  set C : ℝ := (1 / 4) * (1 / 4) ^ p / (1 / 2) ^ (p + 1)
  have hC_pos : 0 < C :=
    div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) p))
      (Real.rpow_pos_of_pos (by norm_num) (p + 1))
  have hbound : ∀ w : ℝ, max 1 (1 / (p - 1)) ≤ w → C * Real.exp (2 * w) ≤ Phi p w := by
    intro w hw
    have hw1 : 1 ≤ w := le_trans (le_max_left _ _) hw
    have hw_pos : 0 < w := by linarith
    have hpw1 : 1 ≤ p * w := by nlinarith
    have hp1w : 0 < (p - 1) * w := mul_pos hp1_pos hw_pos
    have h1 : Real.exp w / 4 ≤ Real.sinh w := hsinh_ge w hw1
    have h2 : (Real.exp (p * w) / 4) ^ p ≤ (Real.sinh (p * w)) ^ p :=
      Real.rpow_le_rpow (by positivity) (hsinh_ge (p * w) hpw1) (le_of_lt hp_pos)
    have h3 : (Real.sinh ((p - 1) * w)) ^ (p + 1) ≤ (Real.exp ((p - 1) * w) / 2) ^ (p + 1) :=
      Real.rpow_le_rpow (le_of_lt (sinh_pos_of_pos hp1w)) (hsinh_le ((p - 1) * w) hp1w) (by linarith)
    have hnum : (Real.exp w / 4) * (Real.exp (p * w) / 4) ^ p ≤
        Real.sinh w * (Real.sinh (p * w)) ^ p :=
      mul_le_mul h1 h2 (by positivity) (le_of_lt (sinh_pos_of_pos hw_pos))
    have hden_pos : 0 < (Real.sinh ((p - 1) * w)) ^ (p + 1) :=
      Real.rpow_pos_of_pos (sinh_pos_of_pos hp1w) (p + 1)
    have hdiv : (Real.exp w / 4) * (Real.exp (p * w) / 4) ^ p / (Real.exp ((p - 1) * w) / 2) ^ (p + 1) ≤
        Phi p w := by
      unfold Phi
      calc
        (Real.exp w / 4) * (Real.exp (p * w) / 4) ^ p / (Real.exp ((p - 1) * w) / 2) ^ (p + 1)
            ≤ Real.sinh w * (Real.sinh (p * w)) ^ p / (Real.exp ((p - 1) * w) / 2) ^ (p + 1) :=
          div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ Real.sinh w * (Real.sinh (p * w)) ^ p / (Real.sinh ((p - 1) * w)) ^ (p + 1) :=
          div_le_div_of_nonneg_left (mul_nonneg (le_of_lt (sinh_pos_of_pos hw_pos)) (le_of_lt (Real.rpow_pos_of_pos (sinh_pos_of_pos (mul_pos hp_pos hw_pos)) p))) hden_pos h3
    have hsimp : (Real.exp w / 4) * (Real.exp (p * w) / 4) ^ p / (Real.exp ((p - 1) * w) / 2) ^ (p + 1) =
        C * Real.exp (2 * w) := by
      have ha : (Real.exp (p * w) / 4) ^ p = Real.exp (p * p * w) * (1 / 4) ^ p := by
        rw [div_eq_mul_inv, Real.mul_rpow (le_of_lt (Real.exp_pos _)) (by norm_num),
          ← Real.exp_mul, show (4 : ℝ)⁻¹ = 1 / 4 by norm_num]
        ring_nf
      have hb : (Real.exp ((p - 1) * w) / 2) ^ (p + 1) =
          Real.exp ((p - 1) * (p + 1) * w) * (1 / 2) ^ (p + 1) := by
        rw [div_eq_mul_inv, Real.mul_rpow (le_of_lt (Real.exp_pos _)) (by norm_num),
          ← Real.exp_mul, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
        ring_nf
      rw [ha, hb]
      dsimp only [C]
      have hexp : Real.exp w * Real.exp (p * p * w) / Real.exp ((p - 1) * (p + 1) * w) =
          Real.exp (2 * w) := by
        rw [← Real.exp_add, ← Real.exp_sub]
        congr 1
        ring
      rw [← hexp]
      have hne1 : Real.exp ((p - 1) * (p + 1) * w) ≠ 0 := (Real.exp_pos _).ne'
      have hne2 : (1 / 2 : ℝ) ^ (p + 1) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) (p + 1)).ne'
      field_simp [hne1, hne2]
    linarith
  have hexp_top : Tendsto (fun w : ℝ => C * Real.exp (2 * w)) atTop atTop :=
    Tendsto.const_mul_atTop hC_pos (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num)))
  exact tendsto_atTop_mono' atTop (eventually_atTop.2 ⟨max 1 (1 / (p - 1)), hbound⟩) hexp_top

/-- Exact algebraic reduction of any genuine 2-cycle (0 < x₁ < x₂) to Phi p w. -/
lemma period2_ratio_eq_Phi {b σ v p x1 x2 : ℝ}
    (_hb : 0 < b) (hσ : 0 < σ) (hv : 0 < v) (hp : 1 < p)
    (hx1 : 0 < x1) (hx12 : x1 < x2)
    (h12 : F1 b σ v p x1 = x2) (h21 : F1 b σ v p x2 = x1) :
    let w := Real.log (x2 / x1) / 2
    0 < w ∧ b ^ p * v / σ ^ (p + 1) = Phi p w ∧
    x1 = (σ * (Real.exp (2 * w) - 1) / (v * Real.exp (2 * w) * (Real.exp (2 * w) ^ (p - 1) - 1))) ^ (1 / p) := by
  intro w
  have hx2 : 0 < x2 := lt_trans hx1 hx12
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have ht_gt : 1 < x2 / x1 := (one_lt_div hx1).2 hx12
  have hw_pos : 0 < w := div_pos (Real.log_pos ht_gt) (by norm_num)
  set t := x2 / x1
  have ht_exp : t = Real.exp (2 * w) := by
    dsimp only [w, t]
    rw [mul_div_cancel₀ _ (by norm_num), Real.exp_log (lt_trans zero_lt_one ht_gt)]
  have hx2_eq : x2 = t * x1 := by dsimp only [t]; field_simp [hx1.ne']
  have hden1 : 0 < σ + v * x1 ^ p := by linarith [mul_pos hv (Real.rpow_pos_of_pos hx1 p)]
  have hden2 : 0 < σ + v * x2 ^ p := by linarith [mul_pos hv (Real.rpow_pos_of_pos hx2 p)]
  have heq1 : x2 * (σ + v * x1 ^ p) = b := by
    unfold F1 at h12; have := (div_eq_iff hden1.ne').1 h12; linarith
  have heq2 : x1 * (σ + v * x2 ^ p) = b := by
    unfold F1 at h21; have := (div_eq_iff hden2.ne').1 h21; linarith
  have htp1 : 1 < t ^ (p - 1) := Real.one_lt_rpow ht_gt hp1_pos
  have htp : 1 < t ^ p := Real.one_lt_rpow ht_gt hp_pos
  have hvx1 : v * x1 ^ p = σ * (t - 1) / (t * (t ^ (p - 1) - 1)) := by
    have hdiff : x2 * (σ + v * x1 ^ p) = x1 * (σ + v * x2 ^ p) := by linarith
    rw [hx2_eq, Real.mul_rpow (by linarith) (le_of_lt hx1)] at hdiff
    have htp_eq : t ^ p = t * t ^ (p - 1) := by
      have ht_pos : 0 < t := by linarith
      rw [← Real.rpow_one_add' (le_of_lt ht_pos) (by linarith)]
      ring_nf
    rw [htp_eq] at hdiff
    have hne : t * (t ^ (p - 1) - 1) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
    field_simp [hne]
    nlinarith [hx1]
  have hb_form : b = σ * x1 * ((t ^ p - 1) / (t ^ (p - 1) - 1)) := by
    rw [← heq1, hx2_eq, hvx1]
    have htp_eq : t ^ p = t * t ^ (p - 1) := by
      rw [← Real.rpow_one_add' (by linarith) (by linarith)]; ring_nf
    rw [htp_eq]
    field_simp [(by linarith : t ≠ 0), (by linarith : t ^ (p - 1) - 1 ≠ 0)]
    ring
  have hratio_t : b ^ p * v / σ ^ (p + 1) = (t - 1) * (t ^ p - 1) ^ p / (t * (t ^ (p - 1) - 1) ^ (p + 1)) := by
    rw [hb_form, Real.mul_rpow (le_of_lt (mul_pos hσ hx1)) (div_nonneg (by linarith) (by linarith)),
      Real.mul_rpow (le_of_lt hσ) (le_of_lt hx1),
      Real.div_rpow (by linarith) (by linarith),
      Real.rpow_add hσ, Real.rpow_one, Real.rpow_add (by linarith : 0 < t ^ (p - 1) - 1), Real.rpow_one]
    have hstep : σ ^ p * x1 ^ p * ((t ^ p - 1) ^ p / (t ^ (p - 1) - 1) ^ p) * v =
        σ ^ p * (v * x1 ^ p) * ((t ^ p - 1) ^ p / (t ^ (p - 1) - 1) ^ p) := by ring
    rw [hstep, hvx1]
    have hne1 : σ ^ p ≠ 0 := (Real.rpow_pos_of_pos hσ p).ne'
    have hne2 : (t ^ (p - 1) - 1) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by linarith) p).ne'
    field_simp [hσ.ne', hne1, (by linarith : t ≠ 0), (by linarith : t ^ (p - 1) - 1 ≠ 0), hne2]
  have ht_sinh : (t - 1) * (t ^ p - 1) ^ p / (t * (t ^ (p - 1) - 1) ^ (p + 1)) = Phi p w := by
    have hs : ∀ c : ℝ, 0 < c → Real.exp (2 * c * w) - 1 = 2 * Real.exp (c * w) * Real.sinh (c * w) := by
      intro c _
      rw [Real.sinh_eq]
      have h1 : Real.exp (c * w) * Real.exp (c * w) = Real.exp (2 * c * w) := by
        rw [← Real.exp_add]; ring_nf
      have h2 : Real.exp (c * w) * Real.exp (-(c * w)) = 1 := by
        rw [← Real.exp_add]; simp
      linarith
    have ht1 : t - 1 = 2 * Real.exp w * Real.sinh w := by
      rw [ht_exp]; simpa using hs 1 one_pos
    have ht2 : t ^ p - 1 = 2 * Real.exp (p * w) * Real.sinh (p * w) := by
      rw [ht_exp, ← Real.exp_mul, show 2 * w * p = 2 * p * w by ring]; exact hs p hp_pos
    have ht3 : t ^ (p - 1) - 1 = 2 * Real.exp ((p - 1) * w) * Real.sinh ((p - 1) * w) := by
      rw [ht_exp, ← Real.exp_mul, show 2 * w * (p - 1) = 2 * (p - 1) * w by ring]
      exact hs (p - 1) hp1_pos
    rw [ht1, ht2, ht3, ht_exp]
    have hsw : 0 < Real.sinh w := sinh_pos_of_pos hw_pos
    have hsp : 0 < Real.sinh (p * w) := sinh_pos_of_pos (mul_pos hp_pos hw_pos)
    have hsp1 : 0 < Real.sinh ((p - 1) * w) := sinh_pos_of_pos (mul_pos hp1_pos hw_pos)
    rw [Real.mul_rpow (by positivity) (le_of_lt hsp),
      Real.mul_rpow (by norm_num) (le_of_lt (Real.exp_pos _)),
      Real.mul_rpow (by positivity) (le_of_lt hsp1),
      Real.mul_rpow (by norm_num) (le_of_lt (Real.exp_pos _)),
      ← Real.exp_mul, ← Real.exp_mul,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    unfold Phi
    have hexp_eq : Real.exp w * Real.exp (p * w * p) =
        Real.exp (2 * w) * Real.exp ((p - 1) * w * (p + 1)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have hnum_eq : 2 * Real.exp w * Real.sinh w * (2 ^ p * Real.exp (p * w * p) * Real.sinh (p * w) ^ p) =
        (2 ^ p * 2 * (Real.exp (2 * w) * Real.exp ((p - 1) * w * (p + 1)))) * (Real.sinh w * Real.sinh (p * w) ^ p) := by
      calc
        2 * Real.exp w * Real.sinh w * (2 ^ p * Real.exp (p * w * p) * Real.sinh (p * w) ^ p)
            = 2 ^ p * 2 * (Real.exp w * Real.exp (p * w * p)) * (Real.sinh w * Real.sinh (p * w) ^ p) := by ring
        _ = 2 ^ p * 2 * (Real.exp (2 * w) * Real.exp ((p - 1) * w * (p + 1))) * (Real.sinh w * Real.sinh (p * w) ^ p) := by
            rw [hexp_eq]
    have hden_eq : Real.exp (2 * w) * (2 ^ p * 2 * Real.exp ((p - 1) * w * (p + 1)) * Real.sinh ((p - 1) * w) ^ (p + 1)) =
        (2 ^ p * 2 * (Real.exp (2 * w) * Real.exp ((p - 1) * w * (p + 1)))) * Real.sinh ((p - 1) * w) ^ (p + 1) := by
      ring
    have hfac_ne : (2 : ℝ) ^ p * 2 * (Real.exp (2 * w) * Real.exp ((p - 1) * w * (p + 1))) ≠ 0 := by positivity
    rw [hnum_eq, hden_eq, mul_div_mul_left _ _ hfac_ne]
  refine ⟨hw_pos, hratio_t.trans ht_sinh, ?_⟩
  rw [← ht_exp]
  have hx1p : x1 ^ p = σ * (t - 1) / (v * t * (t ^ (p - 1) - 1)) := by
    have : x1 ^ p = (v * x1 ^ p) / v := by field_simp [hv.ne']
    rw [this, hvx1]
    field_simp [hv.ne', (by linarith : t ≠ 0), (by linarith : t ^ (p - 1) - 1 ≠ 0)]
  rw [← hx1p, ← Real.rpow_mul (le_of_lt hx1)]
  simp [hp_pos.ne']

/-- Exact Global IFF Theorem for n = 1, all p > 1:
    A genuine 2-cycle exists iff b^p · v · (p - 1)^(p + 1) > p^p · σ^(p + 1). -/
theorem n1_period2_global_iff {b σ v p : ℝ}
    (hb : 0 < b) (hσ : 0 < σ) (hv : 0 < v) (hp : 1 < p) :
    (∃ x1 x2 : ℝ, 0 < x1 ∧ x1 < x2 ∧ F1 b σ v p x1 = x2 ∧ F1 b σ v p x2 = x1) ↔
    p ^ p * σ ^ (p + 1) < b ^ p * v * (p - 1) ^ (p + 1) := by
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have hsp1_pos : 0 < σ ^ (p + 1) := Real.rpow_pos_of_pos hσ (p + 1)
  have hp1p1_pos : 0 < (p - 1) ^ (p + 1) := Real.rpow_pos_of_pos hp1_pos (p + 1)
  constructor
  · rintro ⟨x1, x2, hx1, hx12, h12, h21⟩
    obtain ⟨hw_pos, hPhi, _⟩ := period2_ratio_eq_Phi hb hσ hv hp hx1 hx12 h12 h21
    have hgt := Phi_gt_threshold hp hw_pos
    rw [← hPhi, div_lt_div_iff₀ hp1p1_pos hsp1_pos] at hgt
    linarith
  · intro hthresh
    set R := b ^ p * v / σ ^ (p + 1)
    have hR_gt : p ^ p / (p - 1) ^ (p + 1) < R := by
      dsimp only [R]
      rw [div_lt_div_iff₀ hp1p1_pos hsp1_pos]
      linarith
    have hzero := Phi_tendsto_zero hp
    have htop := Phi_tendsto_atTop hp
    have hev_lo : ∀ᶠ w in nhdsWithin 0 (Set.Ioi 0), Phi p w < R :=
      hzero.eventually (Iio_mem_nhds hR_gt)
    have hev_lo' := hev_lo.and self_mem_nhdsWithin
    obtain ⟨w1, hw1_lt, hw1_pos⟩ := hev_lo'.exists
    obtain ⟨w2, hw2_ge⟩ := (htop.eventually (Ici_mem_atTop R)).and (eventually_ge_atTop (w1 + 1)) |>.exists
    have hcont : ContinuousOn (Phi p) (Set.Icc w1 w2) := by
      intro w hw
      have hw_pos : 0 < w := lt_of_lt_of_le hw1_pos hw.1
      have h3 : Real.sinh ((p - 1) * w) ≠ 0 := (sinh_pos_of_pos (mul_pos hp1_pos hw_pos)).ne'
      unfold Phi
      have hc1 : ContinuousAt (fun t => Real.sinh t) w := Real.continuous_sinh.continuousAt
      have hc2 : ContinuousAt (fun t => (Real.sinh (p * t)) ^ p) w :=
        ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).continuousAt).rpow_const
          (Or.inl (sinh_pos_of_pos (mul_pos hp_pos hw_pos)).ne')
      have hc3 : ContinuousAt (fun t => (Real.sinh ((p - 1) * t)) ^ (p + 1)) w :=
        ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).continuousAt).rpow_const
          (Or.inl h3)
      exact ((hc1.mul hc2).div hc3 (Real.rpow_pos_of_pos (sinh_pos_of_pos (mul_pos hp1_pos hw_pos)) (p + 1)).ne').continuousWithinAt
    have hmem : R ∈ Set.Icc (Phi p w1) (Phi p w2) := ⟨le_of_lt hw1_lt, hw2_ge.1⟩
    obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc (by linarith [hw2_ge.2]) hcont hmem
    have hw_pos : 0 < w := lt_of_lt_of_le hw1_pos hw_mem.1
    set t := Real.exp (2 * w)
    have ht_gt : 1 < t := Real.one_lt_exp_iff.2 (by linarith)
    have htp1 : 1 < t ^ (p - 1) := Real.one_lt_rpow ht_gt hp1_pos
    have htp : 1 < t ^ p := Real.one_lt_rpow ht_gt hp_pos
    set x1 := (σ * (t - 1) / (v * t * (t ^ (p - 1) - 1))) ^ (1 / p)
    set x2 := t * x1
    have hx1_inner : 0 < σ * (t - 1) / (v * t * (t ^ (p - 1) - 1)) :=
      div_pos (mul_pos hσ (by linarith)) (mul_pos (mul_pos hv (by linarith)) (by linarith))
    have hx1_pos : 0 < x1 := Real.rpow_pos_of_pos hx1_inner (1 / p)
    have hx1_lt : x1 < x2 := by dsimp only [x2]; nlinarith
    have hx1p : x1 ^ p = σ * (t - 1) / (v * t * (t ^ (p - 1) - 1)) := by
      dsimp only [x1]
      rw [← Real.rpow_mul (le_of_lt hx1_inner)]
      simp [hp_pos.ne']
    have hvx1 : v * x1 ^ p = σ * (t - 1) / (t * (t ^ (p - 1) - 1)) := by
      rw [hx1p]; field_simp [hv.ne', (by linarith : t ≠ 0), (by linarith : t ^ (p - 1) - 1 ≠ 0)]
    -- Relate Phi p w back to t-expression
    have ht_sinh : (t - 1) * (t ^ p - 1) ^ p / (t * (t ^ (p - 1) - 1) ^ (p + 1)) = Phi p w := by
      have hs : ∀ c : ℝ, 0 < c → Real.exp (2 * c * w) - 1 = 2 * Real.exp (c * w) * Real.sinh (c * w) := by
        intro c _
        rw [Real.sinh_eq]
        have h1 : Real.exp (c * w) * Real.exp (c * w) = Real.exp (2 * c * w) := by
          rw [← Real.exp_add]; ring_nf
        have h2 : Real.exp (c * w) * Real.exp (-(c * w)) = 1 := by
          rw [← Real.exp_add]; simp
        linarith
      have ht1 : t - 1 = 2 * Real.exp w * Real.sinh w := by
        dsimp only [t]; simpa using hs 1 one_pos
      have ht2 : t ^ p - 1 = 2 * Real.exp (p * w) * Real.sinh (p * w) := by
        dsimp only [t]; rw [← Real.exp_mul, show 2 * w * p = 2 * p * w by ring]; exact hs p hp_pos
      have ht3 : t ^ (p - 1) - 1 = 2 * Real.exp ((p - 1) * w) * Real.sinh ((p - 1) * w) := by
        dsimp only [t]; rw [← Real.exp_mul, show 2 * w * (p - 1) = 2 * (p - 1) * w by ring]
        exact hs (p - 1) hp1_pos
      rw [ht1, ht2, ht3]
      dsimp only [t]
      have hsp : 0 < Real.sinh (p * w) := sinh_pos_of_pos (mul_pos hp_pos hw_pos)
      have hsp1 : 0 < Real.sinh ((p - 1) * w) := sinh_pos_of_pos (mul_pos hp1_pos hw_pos)
      rw [Real.mul_rpow (by positivity) (le_of_lt hsp),
        Real.mul_rpow (by norm_num) (le_of_lt (Real.exp_pos _)),
        Real.mul_rpow (by positivity) (le_of_lt hsp1),
        Real.mul_rpow (by norm_num) (le_of_lt (Real.exp_pos _)),
        ← Real.exp_mul, ← Real.exp_mul,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      unfold Phi
      have hexp_eq : Real.exp w * Real.exp (p * w * p) =
          Real.exp (2 * w) * Real.exp ((p - 1) * w * (p + 1)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hnum_eq : 2 * Real.exp w * Real.sinh w * (2 ^ p * Real.exp (p * w * p) * Real.sinh (p * w) ^ p) =
          (2 ^ p * 2 * (Real.exp (2 * w) * Real.exp ((p - 1) * w * (p + 1)))) * (Real.sinh w * Real.sinh (p * w) ^ p) := by
        calc
          2 * Real.exp w * Real.sinh w * (2 ^ p * Real.exp (p * w * p) * Real.sinh (p * w) ^ p)
              = 2 ^ p * 2 * (Real.exp w * Real.exp (p * w * p)) * (Real.sinh w * Real.sinh (p * w) ^ p) := by ring
          _ = 2 ^ p * 2 * (Real.exp (2 * w) * Real.exp ((p - 1) * w * (p + 1))) * (Real.sinh w * Real.sinh (p * w) ^ p) := by
              rw [hexp_eq]
      have hden_eq : Real.exp (2 * w) * (2 ^ p * 2 * Real.exp ((p - 1) * w * (p + 1)) * Real.sinh ((p - 1) * w) ^ (p + 1)) =
          (2 ^ p * 2 * (Real.exp (2 * w) * Real.exp ((p - 1) * w * (p + 1)))) * Real.sinh ((p - 1) * w) ^ (p + 1) := by
        ring
      have hfac_ne : (2 : ℝ) ^ p * 2 * (Real.exp (2 * w) * Real.exp ((p - 1) * w * (p + 1))) ≠ 0 := by positivity
      rw [hnum_eq, hden_eq, mul_div_mul_left _ _ hfac_ne]
    have htp_eq : t ^ p = t * t ^ (p - 1) := by
      rw [← Real.rpow_one_add' (by linarith) (by linarith)]; ring_nf
    have hprod1 : x2 * (σ + v * x1 ^ p) = σ * x1 * ((t ^ p - 1) / (t ^ (p - 1) - 1)) := by
      dsimp only [x2]
      rw [hvx1, htp_eq]
      field_simp [(by linarith : t ≠ 0), (by linarith : t ^ (p - 1) - 1 ≠ 0)]
      ring
    have hprod_eq_b : σ * x1 * ((t ^ p - 1) / (t ^ (p - 1) - 1)) = b := by
      have hposL : 0 < σ * x1 * ((t ^ p - 1) / (t ^ (p - 1) - 1)) :=
        mul_pos (mul_pos hσ hx1_pos) (div_pos (by linarith) (by linarith))
      have hpow_eq : (σ * x1 * ((t ^ p - 1) / (t ^ (p - 1) - 1))) ^ p = b ^ p := by
        rw [Real.mul_rpow (le_of_lt (mul_pos hσ hx1_pos)) (div_nonneg (by linarith) (by linarith)),
          Real.mul_rpow (le_of_lt hσ) (le_of_lt hx1_pos),
          Real.div_rpow (by linarith) (by linarith)]
        have h1 : b ^ p * v / σ ^ (p + 1) = (t - 1) * (t ^ p - 1) ^ p / (t * (t ^ (p - 1) - 1) ^ (p + 1)) := by
          rw [ht_sinh, hw_eq]
        rw [Real.rpow_add hσ, Real.rpow_one, Real.rpow_add (by linarith : 0 < t ^ (p - 1) - 1), Real.rpow_one] at h1
        have h2 : σ ^ p * x1 ^ p * ((t ^ p - 1) ^ p / (t ^ (p - 1) - 1) ^ p) * v =
            σ ^ p * (v * x1 ^ p) * ((t ^ p - 1) ^ p / (t ^ (p - 1) - 1) ^ p) := by ring
        have h3 : σ ^ p * (v * x1 ^ p) * ((t ^ p - 1) ^ p / (t ^ (p - 1) - 1) ^ p) = b ^ p * v := by
          rw [hvx1]
          have hne1 : σ ^ p ≠ 0 := (Real.rpow_pos_of_pos hσ p).ne'
          have hne2 : (t ^ (p - 1) - 1) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by linarith) p).ne'
          field_simp [hσ.ne', hne1, (by linarith : t ≠ 0), (by linarith : t ^ (p - 1) - 1 ≠ 0), hne2] at h1 ⊢
          nlinarith
        nlinarith
      have hinv := congrArg (fun z : ℝ => z ^ (1 / p)) hpow_eq
      rw [← Real.rpow_mul (le_of_lt hposL), ← Real.rpow_mul (le_of_lt hb)] at hinv
      simpa [hp_pos.ne'] using hinv
    have hF12 : F1 b σ v p x1 = x2 := by
      unfold F1
      have hden : 0 < σ + v * x1 ^ p := by linarith [mul_pos hv (Real.rpow_pos_of_pos hx1_pos p)]
      rw [div_eq_iff hden.ne']
      linarith
    have hF21 : F1 b σ v p x2 = x1 := by
      unfold F1
      have hx2_pos : 0 < x2 := lt_trans hx1_pos hx1_lt
      have hden : 0 < σ + v * x2 ^ p := by linarith [mul_pos hv (Real.rpow_pos_of_pos hx2_pos p)]
      rw [div_eq_iff hden.ne']
      have hx2p : x2 ^ p = t ^ p * x1 ^ p := Real.mul_rpow (by linarith) (le_of_lt hx1_pos)
      have h2 : x1 * (σ + v * x2 ^ p) = σ * x1 * ((t ^ p - 1) / (t ^ (p - 1) - 1)) := by
        rw [hx2p, show v * (t ^ p * x1 ^ p) = t ^ p * (v * x1 ^ p) by ring, hvx1, htp_eq]
        field_simp [(by linarith : t ≠ 0), (by linarith : t ^ (p - 1) - 1 ≠ 0)]
        ring
      linarith
    exact ⟨x1, x2, hx1_pos, hx1_lt, hF12, hF21⟩

/-- Uniqueness of the genuine 2-cycle above the threshold for all p > 1. -/
theorem n1_period2_unique {b σ v p x1 x2 y1 y2 : ℝ}
    (hb : 0 < b) (hσ : 0 < σ) (hv : 0 < v) (hp : 1 < p)
    (hx1 : 0 < x1) (hx12 : x1 < x2) (h12 : F1 b σ v p x1 = x2) (h21 : F1 b σ v p x2 = x1)
    (hy1 : 0 < y1) (hy12 : y1 < y2) (g12 : F1 b σ v p y1 = y2) (g21 : F1 b σ v p y2 = y1) :
    x1 = y1 ∧ x2 = y2 := by
  obtain ⟨hw1, hP1, hx1_eq⟩ := period2_ratio_eq_Phi hb hσ hv hp hx1 hx12 h12 h21
  obtain ⟨hw2, hP2, hy1_eq⟩ := period2_ratio_eq_Phi hb hσ hv hp hy1 hy12 g12 g21
  have hw_eq : Real.log (x2 / x1) / 2 = Real.log (y2 / y1) / 2 :=
    (Phi_strictMono hp).injOn hw1 hw2 (hP1.symm.trans hP2)
  have hx1_y1 : x1 = y1 := by rw [hx1_eq, hy1_eq, hw_eq]
  have hlog : Real.log (x2 / x1) = Real.log (y2 / y1) := by linarith
  have hdiv : x2 / x1 = y2 / y1 := by
    have := congrArg Real.exp hlog
    rwa [Real.exp_log (div_pos (lt_trans hx1 hx12) hx1),
      Real.exp_log (div_pos (lt_trans hy1 hy12) hy1)] at this
  have hx2_y2 : x2 = y2 := by
    rw [hx1_y1] at hdiv
    exact (div_left_inj₀ hy1.ne').1 hdiv
  exact ⟨hx1_y1, hx2_y2⟩

/-! ## Section 4: Exact n = 3 Primitive Witness Showing p · q_U < 1 is Not Necessary -/

/-- Primitive (strictly positive) n = 3, p = 2 witness: b = (7,7,7), σ = (4,4,4), V = J₃.
    x* = (1,1,1) is an exact fixed point with p · q_{U,2} = 294/211 > 1 and p · q_{F(L),2} > 1,
    yet every eigenvalue μ of A* = (1/7) J₃ satisfies μ ∈ {0, 3/7}, hence p · |μ| ≤ 6/7 < 1. -/
theorem witness_n3_qU_not_necessary :
    let b : Fin 3 → ℝ := fun _ => 7
    let σ : Fin 3 → ℝ := fun _ => 4
    let V : Fin 3 → Fin 3 → ℝ := fun _ _ => 1
    let xs : Fin 3 → ℝ := fun _ => 1
    let U : Fin 3 → ℝ := fun i => b i / σ i
    let L : Fin 3 → ℝ := F b σ V 2 U
    let FL : Fin 3 → ℝ := F b σ V 2 L
    let qU : ℝ := S V 2 U 0 / (σ 0 + S V 2 U 0)
    let qFL : ℝ := S V 2 FL 0 / (σ 0 + S V 2 FL 0)
    F b σ V 2 xs = xs ∧
    (2 : ℝ) * qU = 294 / 211 ∧
    1 < (2 : ℝ) * qU ∧
    1 < (2 : ℝ) * qFL ∧
    (∀ i j, Astar σ V 2 xs i j = 1 / 7) ∧
    (∀ (v : Fin 3 → ℝ) (μ : ℝ), (∃ i, v i ≠ 0) →
      (∀ i, ∑ j : Fin 3, Astar σ V 2 xs i j * v j = μ * v i) →
      (μ = 3 / 7 ∨ μ = 0) ∧ (2 : ℝ) * |μ| ≤ 6 / 7) := by
  intro b σ V xs U L FL qU qFL
  have hS_xs : ∀ i, S V 2 xs i = 3 := by
    intro i; unfold S; simp [V, xs]
  have hfix : F b σ V 2 xs = xs := by
    funext i; unfold F; rw [hS_xs i]; norm_num [b, σ, xs]
  have hSU : S V 2 U 0 = 147 / 16 := by
    unfold S; simp [V, U, b, σ]; norm_num
  have hqU : (2 : ℝ) * qU = 294 / 211 := by
    dsimp only [qU]; rw [hSU]; norm_num [σ]
  have hL : ∀ j, L j = 112 / 211 := by
    intro j; dsimp only [L]; unfold F S
    simp [V, U, b, σ]; norm_num
  have hFL : ∀ j, FL j = 7 / (4 + 3 * (112 / 211 : ℝ) ^ 2) := by
    intro j; dsimp only [FL]; unfold F S
    simp [V, hL, b, σ]
  have hqFL_gt : 1 < (2 : ℝ) * qFL := by
    dsimp only [qFL]; unfold S
    simp [V, hFL, σ]; norm_num
  have hA : ∀ i j, Astar σ V 2 xs i j = 1 / 7 := by
    intro i j; unfold Astar; rw [hS_xs i]; norm_num [V, xs, σ]
  refine ⟨hfix, hqU, by linarith, hqFL_gt, hA, ?_⟩
  intro v μ ⟨i0, hi0⟩ heig
  have hrow : ∀ i, (1 / 7 : ℝ) * (v 0 + v 1 + v 2) = μ * v i := by
    intro i
    have hi := heig i
    simp [hA, Fin.sum_univ_three] at hi
    linarith
  have hsum : (3 / 7 : ℝ) * (v 0 + v 1 + v 2) = μ * (v 0 + v 1 + v 2) := by
    linarith [hrow 0, hrow 1, hrow 2]
  by_cases hs : v 0 + v 1 + v 2 = 0
  · have hμ0 : μ = 0 := by
      have h0 := hrow i0
      rw [hs, mul_zero] at h0
      exact (mul_eq_zero.1 h0.symm).resolve_right hi0
    exact ⟨Or.inr hμ0, by rw [hμ0]; norm_num⟩
  · have hμ37 : μ = 3 / 7 := by
      have : (μ - 3 / 7) * (v 0 + v 1 + v 2) = 0 := by linarith
      linarith [(mul_eq_zero.1 this).resolve_right hs]
    exact ⟨Or.inl hμ37, by rw [hμ37]; norm_num⟩


/-! ## Section 5: n = 2, p = 2 Counterexample Showing Local Spectral Stability Does Not Imply Global Convergence -/

/-- Exact n = 2, p = 2 bistable counterexample: b = (6,6), σ = (2,2), V = [[0,1],[1,0]].
    Both x1 = (1,2) and x2 = (2,1) are positive fixed points with
    A*_{x1} = [[0,2/3],[1/3,0]] and A*_{x2} = [[0,1/3],[2/3,0]],
    every real eigenvalue μ of A* satisfies μ² = 2/9 and p · |μ| = 2√2/3 < 1,
    there is also a diagonal 2-cycle (1,1) ↔ (2,2), and therefore no single global
    attractor exists on ℝ_{>0}². -/
theorem witness_n2_local_not_global :
    let b : Fin 2 → ℝ := fun _ => 6
    let σ : Fin 2 → ℝ := fun _ => 2
    let V : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 0 else 1
    let x1 : Fin 2 → ℝ := ![1, 2]
    let x2 : Fin 2 → ℝ := ![2, 1]
    let d1 : Fin 2 → ℝ := ![1, 1]
    let d2 : Fin 2 → ℝ := ![2, 2]
    x1 ≠ x2 ∧
    (∀ i, 0 < x1 i) ∧ (∀ i, 0 < x2 i) ∧
    F b σ V 2 x1 = x1 ∧ F b σ V 2 x2 = x2 ∧
    F b σ V 2 d1 = d2 ∧ F b σ V 2 d2 = d1 ∧
    (Astar σ V 2 x1 0 0 = 0 ∧ Astar σ V 2 x1 0 1 = 2 / 3 ∧
     Astar σ V 2 x1 1 0 = 1 / 3 ∧ Astar σ V 2 x1 1 1 = 0) ∧
    (Astar σ V 2 x2 0 0 = 0 ∧ Astar σ V 2 x2 0 1 = 1 / 3 ∧
     Astar σ V 2 x2 1 0 = 2 / 3 ∧ Astar σ V 2 x2 1 1 = 0) ∧
    (∀ (v : Fin 2 → ℝ) (μ : ℝ), (∃ i, v i ≠ 0) →
      (∀ i, ∑ j : Fin 2, Astar σ V 2 x1 i j * v j = μ * v i) →
      μ ^ 2 = 2 / 9 ∧ (2 : ℝ) * |μ| = 2 * Real.sqrt 2 / 3 ∧ (2 : ℝ) * |μ| < 1) ∧
    (∀ (v : Fin 2 → ℝ) (μ : ℝ), (∃ i, v i ≠ 0) →
      (∀ i, ∑ j : Fin 2, Astar σ V 2 x2 i j * v j = μ * v i) →
      μ ^ 2 = 2 / 9 ∧ (2 : ℝ) * |μ| = 2 * Real.sqrt 2 / 3 ∧ (2 : ℝ) * |μ| < 1) ∧
    (¬ ∃ x_glob : Fin 2 → ℝ, ∀ x0 : Fin 2 → ℝ, (∀ i, 0 < x0 i) →
      Tendsto (fun k => (F b σ V 2)^[k] x0) atTop (nhds x_glob)) := by
  intro b σ V x1 x2 d1 d2
  have hne : x1 ≠ x2 := by
    intro h
    have := congrFun h 0
    norm_num [x1, x2] at this
  have hx1_pos : ∀ i, 0 < x1 i := by
    intro i; fin_cases i <;> norm_num [x1]
  have hx2_pos : ∀ i, 0 < x2 i := by
    intro i; fin_cases i <;> norm_num [x2]
  have hS1_0 : S V 2 x1 0 = 4 := by
    unfold S; simp [Fin.sum_univ_two, V, x1]; norm_num
  have hS1_1 : S V 2 x1 1 = 1 := by
    unfold S; simp [Fin.sum_univ_two, V, x1]
  have hS2_0 : S V 2 x2 0 = 1 := by
    unfold S; simp [Fin.sum_univ_two, V, x2]
  have hS2_1 : S V 2 x2 1 = 4 := by
    unfold S; simp [Fin.sum_univ_two, V, x2]; norm_num
  have hfix1 : F b σ V 2 x1 = x1 := by
    funext i; fin_cases i
    · dsimp; unfold F; rw [hS1_0]; norm_num [b, σ, x1]
    · dsimp; unfold F; rw [hS1_1]; norm_num [b, σ, x1]
  have hfix2 : F b σ V 2 x2 = x2 := by
    funext i; fin_cases i
    · dsimp; unfold F; rw [hS2_0]; norm_num [b, σ, x2]
    · dsimp; unfold F; rw [hS2_1]; norm_num [b, σ, x2]
  have hd12 : F b σ V 2 d1 = d2 := by
    funext i; fin_cases i
    · unfold F S; simp [Fin.sum_univ_two, V, d1, d2, b, σ]; norm_num
    · unfold F S; simp [Fin.sum_univ_two, V, d1, d2, b, σ]; norm_num
  have hd21 : F b σ V 2 d2 = d1 := by
    funext i; fin_cases i
    · unfold F S; simp [Fin.sum_univ_two, V, d1, d2, b, σ]; norm_num
    · unfold F S; simp [Fin.sum_univ_two, V, d1, d2, b, σ]; norm_num
  have hA1 : Astar σ V 2 x1 0 0 = 0 ∧ Astar σ V 2 x1 0 1 = 2 / 3 ∧
      Astar σ V 2 x1 1 0 = 1 / 3 ∧ Astar σ V 2 x1 1 1 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold Astar; rw [hS1_0]; norm_num [V, σ, x1]
    · unfold Astar; rw [hS1_0]; norm_num [V, σ, x1]
    · unfold Astar; rw [hS1_1]; norm_num [V, σ, x1]
    · unfold Astar; rw [hS1_1]; norm_num [V, σ, x1]
  have hA2 : Astar σ V 2 x2 0 0 = 0 ∧ Astar σ V 2 x2 0 1 = 1 / 3 ∧
      Astar σ V 2 x2 1 0 = 2 / 3 ∧ Astar σ V 2 x2 1 1 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold Astar; rw [hS2_0]; norm_num [V, σ, x2]
    · unfold Astar; rw [hS2_0]; norm_num [V, σ, x2]
    · unfold Astar; rw [hS2_1]; norm_num [V, σ, x2]
    · unfold Astar; rw [hS2_1]; norm_num [V, σ, x2]
  have hsqrt_bound : ∀ μ : ℝ, μ ^ 2 = 2 / 9 →
      (2 : ℝ) * |μ| = 2 * Real.sqrt 2 / 3 ∧ (2 : ℝ) * |μ| < 1 := by
    intro μ hμ2
    have habs : |μ| = Real.sqrt 2 / 3 := by
      have h1 : Real.sqrt (μ ^ 2) = |μ| := Real.sqrt_sq_eq_abs μ
      rw [hμ2] at h1
      rw [← h1, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
      have h9 : Real.sqrt 9 = 3 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h9]
    have h2eq : (2 : ℝ) * |μ| = 2 * Real.sqrt 2 / 3 := by rw [habs]; ring
    have hlt : (2 : ℝ) * |μ| < 1 := by
      have hsq : ((2 : ℝ) * |μ|) ^ 2 = 8 / 9 := by
        calc ((2 : ℝ) * |μ|) ^ 2 = 4 * |μ| ^ 2 := by ring
          _ = 4 * μ ^ 2 := by rw [sq_abs]
          _ = 8 / 9 := by rw [hμ2]; norm_num
      nlinarith [abs_nonneg μ]
    exact ⟨h2eq, hlt⟩
  have heig1 : ∀ (v : Fin 2 → ℝ) (μ : ℝ), (∃ i, v i ≠ 0) →
      (∀ i, ∑ j : Fin 2, Astar σ V 2 x1 i j * v j = μ * v i) →
      μ ^ 2 = 2 / 9 ∧ (2 : ℝ) * |μ| = 2 * Real.sqrt 2 / 3 ∧ (2 : ℝ) * |μ| < 1 := by
    intro v μ ⟨i0, hi0⟩ heig
    have h0 := heig 0
    have h1 := heig 1
    simp [Fin.sum_univ_two, hA1.1, hA1.2.1, hA1.2.2.1, hA1.2.2.2] at h0 h1
    have hμ2 : μ ^ 2 = 2 / 9 := by
      have hm0 : (μ ^ 2 - 2 / 9) * v 0 = 0 := by
        calc (μ ^ 2 - 2 / 9) * v 0 = μ * (μ * v 0) - (2 / 9) * v 0 := by ring
          _ = μ * ((2 / 3) * v 1) - (2 / 9) * v 0 := by rw [← h0]
          _ = (2 / 3) * (μ * v 1) - (2 / 9) * v 0 := by ring
          _ = (2 / 3) * ((3 : ℝ)⁻¹ * v 0) - (2 / 9) * v 0 := by rw [← h1]
          _ = 0 := by ring
      have hm1 : (μ ^ 2 - 2 / 9) * v 1 = 0 := by
        calc (μ ^ 2 - 2 / 9) * v 1 = μ * (μ * v 1) - (2 / 9) * v 1 := by ring
          _ = μ * ((3 : ℝ)⁻¹ * v 0) - (2 / 9) * v 1 := by rw [← h1]
          _ = (1 / 3) * (μ * v 0) - (2 / 9) * v 1 := by ring
          _ = (1 / 3) * ((2 / 3) * v 1) - (2 / 9) * v 1 := by rw [← h0]
          _ = 0 := by ring
      fin_cases i0
      · linarith [(mul_eq_zero.1 hm0).resolve_right hi0]
      · linarith [(mul_eq_zero.1 hm1).resolve_right hi0]
    exact ⟨hμ2, hsqrt_bound μ hμ2⟩
  have heig2 : ∀ (v : Fin 2 → ℝ) (μ : ℝ), (∃ i, v i ≠ 0) →
      (∀ i, ∑ j : Fin 2, Astar σ V 2 x2 i j * v j = μ * v i) →
      μ ^ 2 = 2 / 9 ∧ (2 : ℝ) * |μ| = 2 * Real.sqrt 2 / 3 ∧ (2 : ℝ) * |μ| < 1 := by
    intro v μ ⟨i0, hi0⟩ heig
    have h0 := heig 0
    have h1 := heig 1
    simp [Fin.sum_univ_two, hA2.1, hA2.2.1, hA2.2.2.1, hA2.2.2.2] at h0 h1
    have hμ2 : μ ^ 2 = 2 / 9 := by
      have hm0 : (μ ^ 2 - 2 / 9) * v 0 = 0 := by
        calc (μ ^ 2 - 2 / 9) * v 0 = μ * (μ * v 0) - (2 / 9) * v 0 := by ring
          _ = μ * ((3 : ℝ)⁻¹ * v 1) - (2 / 9) * v 0 := by rw [← h0]
          _ = (1 / 3) * (μ * v 1) - (2 / 9) * v 0 := by ring
          _ = (1 / 3) * ((2 / 3) * v 0) - (2 / 9) * v 0 := by rw [← h1]
          _ = 0 := by ring
      have hm1 : (μ ^ 2 - 2 / 9) * v 1 = 0 := by
        calc (μ ^ 2 - 2 / 9) * v 1 = μ * (μ * v 1) - (2 / 9) * v 1 := by ring
          _ = μ * ((2 / 3) * v 0) - (2 / 9) * v 1 := by rw [← h1]
          _ = (2 / 3) * (μ * v 0) - (2 / 9) * v 1 := by ring
          _ = (2 / 3) * ((3 : ℝ)⁻¹ * v 1) - (2 / 9) * v 1 := by rw [← h0]
          _ = 0 := by ring
      fin_cases i0
      · linarith [(mul_eq_zero.1 hm0).resolve_right hi0]
      · linarith [(mul_eq_zero.1 hm1).resolve_right hi0]
    exact ⟨hμ2, hsqrt_bound μ hμ2⟩
  have hno_glob : ¬ ∃ x_glob : Fin 2 → ℝ, ∀ x0 : Fin 2 → ℝ, (∀ i, 0 < x0 i) →
      Tendsto (fun k => (F b σ V 2)^[k] x0) atTop (nhds x_glob) := by
    rintro ⟨xg, hxg⟩
    have ht1 : Tendsto (fun k => (F b σ V 2)^[k] x1) atTop (nhds xg) := hxg x1 hx1_pos
    have ht2 : Tendsto (fun k => (F b σ V 2)^[k] x2) atTop (nhds xg) := hxg x2 hx2_pos
    have hconst1 : (fun k => (F b σ V 2)^[k] x1) = fun _ => x1 := by
      funext k; exact Function.iterate_fixed hfix1 k
    have hconst2 : (fun k => (F b σ V 2)^[k] x2) = fun _ => x2 := by
      funext k; exact Function.iterate_fixed hfix2 k
    rw [hconst1] at ht1
    rw [hconst2] at ht2
    have eq1 : x1 = xg := tendsto_nhds_unique tendsto_const_nhds ht1
    have eq2 : x2 = xg := tendsto_nhds_unique tendsto_const_nhds ht2
    exact hne (eq1.trans eq2.symm)
  exact ⟨hne, hx1_pos, hx2_pos, hfix1, hfix2, hd12, hd21, hA1, hA2, heig1, heig2, hno_glob⟩

end DivNormPgt1


end

#print axioms DivNormPgt1.jacobian_partial_at_fixed_point
#print axioms DivNormPgt1.similarity_eigenvalue_iff
#print axioms DivNormPgt1.period_doubling_eigenvalue_iff
#print axioms DivNormPgt1.n1_threshold_iff
#print axioms DivNormPgt1.n1_threshold_p2_recovers
#print axioms DivNormPgt1.n1_period2_global_iff
#print axioms DivNormPgt1.n1_period2_unique
#print axioms DivNormPgt1.witness_n3_qU_not_necessary
#print axioms DivNormPgt1.witness_n2_local_not_global
