import divnorm_sandwich_and_refutation
import divnorm_p_gt_1_spectral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The row-sum threshold for the divisive normalization iteration

For `F i x = b i / (σ i + ∑ j, V i j * x j ^ p)` with `p > 1`, put `U j = b j / σ j` and
`κ i = (∑ j, V i j * U j ^ p) / σ i`.

* `GenSys.xMinus_eq_xPlus_of_rowSum_le`: if `κ i ≤ p ^ p / (p - 1) ^ (p + 1)` for every `i`,
  the two extreme limits of the order interval iteration coincide.
* `GenSys.globally_convergent_of_rowSum_le`: hence every positive orbit converges to one
  positive fixed point.
* `GenSys.not_globally_convergent_of_rowSum_eq`: if all `κ i` are equal to one number larger
  than the threshold, global convergence fails.
-/

open scoped BigOperators
open Filter Topology

namespace DivNormSandwichAndRefutation

/-- `z ↦ z ^ (-p)` is convex on the positive half-line for `p ≥ 1`. -/
lemma convexOn_rpow_neg {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun z : ℝ => z ^ (-p)) := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx0 : 0 < x := hx
  have hy0 : 0 < y := hy
  have hz0 : 0 < a • x + b • y := (convex_Ioi (0 : ℝ)) hx hy ha hb hab
  simp only [smul_eq_mul] at hz0 ⊢
  have h1 : (a * x + b * y)⁻¹ ≤ a * x⁻¹ + b * y⁻¹ := by
    have e : (a * x⁻¹ + b * y⁻¹) * (a * x + b * y) =
        (a + b) ^ 2 + a * b * (x - y) ^ 2 / (x * y) := by
      field_simp; ring
    have h0 : 0 ≤ a * b * (x - y) ^ 2 / (x * y) := by positivity
    rw [← one_div, div_le_iff₀ hz0, e, hab]
    linarith
  have h2 := (convexOn_rpow hp).2 (Set.mem_Ici.2 (inv_pos.2 hx0).le)
    (Set.mem_Ici.2 (inv_pos.2 hy0).le) ha hb hab
  simp only [smul_eq_mul] at h2
  have h3 := Real.rpow_le_rpow (inv_pos.2 hz0).le h1 (by linarith : (0 : ℝ) ≤ p)
  rw [Real.rpow_neg hz0.le, Real.rpow_neg hx0.le, Real.rpow_neg hy0.le,
    ← Real.inv_rpow hz0.le, ← Real.inv_rpow hx0.le, ← Real.inv_rpow hy0.le]
  exact h3.trans h2

/-- Convexity of `z ↦ z ^ (-p)` applied to a two-point average. Here `P = R ^ p`. -/
lemma two_point_ineq {p R t : ℝ} (hp : 1 < p) (hR : 1 < R) (ht : 0 ≤ t) :
    (1 + t) ^ (-p) ≤ R * (1 + R ^ p * t) ^ (-p) +
      (1 - R / R ^ p) * ((R ^ p - 1) / (R ^ p - R)) ^ (-p) := by
  have hR0 : 0 < R := by linarith
  have hPR : R < R ^ p := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt hR hp
  set P := R ^ p with hP
  have hP0 : 0 < P := by linarith
  have hq : 0 < (P - 1) / (P - R) := div_pos (by linarith) (by linarith)
  have hc : 0 < 1 + P * t := by positivity
  have hcR : 0 < (1 + P * t) / R := by positivity
  have hconv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun z : ℝ => z ^ (-p)) :=
    convexOn_rpow_neg hp.le
  have hl0 : 0 ≤ R / P := by positivity
  have hl1 : 0 ≤ 1 - R / P := by
    have : R / P < 1 := (div_lt_one hP0).2 hPR
    linarith
  have hl : R / P + (1 - R / P) = 1 := by ring
  have h := hconv.2 (Set.mem_Ioi.2 hcR) (Set.mem_Ioi.2 hq) hl0 hl1 hl
  have hPRne : P - R ≠ 0 := by linarith
  have hlin : (R / P) • ((1 + P * t) / R) + (1 - R / P) • ((P - 1) / (P - R)) = 1 + t := by
    simp only [smul_eq_mul]
    field_simp
    ring
  have hpow : ((1 + P * t) / R) ^ (-p) = P * (1 + P * t) ^ (-p) := by
    rw [Real.div_rpow hc.le hR0.le, Real.rpow_neg hR0.le p, ← hP, div_inv_eq_mul, mul_comm]
  rw [hlin] at h
  simp only [smul_eq_mul] at h
  rw [hpow] at h
  have h2 : R / P * (P * (1 + P * t) ^ (-p)) = R * (1 + P * t) ^ (-p) := by
    field_simp
  linarith [h, h2]

/-- The scalar bound: `(R - 1) / K R` exceeds the critical value for every ratio `R > 1`. -/
lemma critical_lt {p R : ℝ} (hp : 1 < p) (hR : 1 < R) :
    p ^ p / (p - 1) ^ (p + 1) * ((1 - R / R ^ p) * ((R ^ p - 1) / (R ^ p - R)) ^ (-p)) < R - 1 := by
  have hR0 : 0 < R := by linarith
  have hPR : R < R ^ p := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt hR hp
  set P := R ^ p with hP
  have hP0 : 0 < P := by linarith
  have hPRpos : 0 < P - R := by linarith
  have hP1 : 0 < P - 1 := by linarith
  set q := (P - 1) / (P - R) with hq
  have hq0 : 0 < q := div_pos hP1 hPRpos
  have hqp : 0 < q ^ (-p) := Real.rpow_pos_of_pos hq0 _
  have h1RP : 0 < 1 - R / P := by
    have : R / P < 1 := (div_lt_one hP0).2 hPR
    linarith
  set K := (1 - R / P) * q ^ (-p) with hK
  have hK0 : 0 < K := mul_pos h1RP hqp
  have hv : 0 < (R - 1) / K := div_pos (by linarith) hK0
  have hy : 0 < q⁻¹ / R := by positivity
  have hyx : q⁻¹ / R < q⁻¹ := div_lt_self (by positivity) hR
  have hxp : (q⁻¹) ^ p = q ^ (-p) := by
    rw [Real.inv_rpow hq0.le, Real.rpow_neg hq0.le]
  have hyp : (q⁻¹ / R) ^ p = q ^ (-p) / P := by
    rw [Real.div_rpow (by positivity) hR0.le, hxp]
  have hcyc := (DivNormPgt1.n1_period2_global_iff (b := 1) (σ := 1) (v := (R - 1) / K) (p := p)
    one_pos one_pos hv hp).1 ⟨q⁻¹ / R, q⁻¹, hy, hyx, by
      unfold DivNormPgt1.F1
      rw [hyp, hK]
      have : 1 + (R - 1) / ((1 - R / P) * q ^ (-p)) * (q ^ (-p) / P) = q := by
        have h1 : (R - 1) / ((1 - R / P) * q ^ (-p)) * (q ^ (-p) / P) = (R - 1) / (P - R) := by
          have : (1 - R / P) = (P - R) / P := by field_simp
          rw [this]
          field_simp
        rw [h1, hq]
        field_simp
        ring
      rw [this, one_div], by
      unfold DivNormPgt1.F1
      rw [hxp, hK]
      have : 1 + (R - 1) / ((1 - R / P) * q ^ (-p)) * (q ^ (-p)) = R * q := by
        have h1 : (R - 1) / ((1 - R / P) * q ^ (-p)) * (q ^ (-p)) = P * (R - 1) / (P - R) := by
          have : (1 - R / P) = (P - R) / P := by field_simp
          rw [this]
          field_simp
        rw [h1, hq]
        field_simp
        ring
      rw [this, one_div, mul_inv, div_eq_mul_inv, mul_comm]⟩
  rw [Real.one_rpow, Real.one_rpow, mul_one, one_mul] at hcyc
  have hpm : 0 < (p - 1) ^ (p + 1) := Real.rpow_pos_of_pos (by linarith) _
  have h3 : p ^ p / (p - 1) ^ (p + 1) < (R - 1) / K := (div_lt_iff₀ hpm).2 hcyc
  exact (lt_div_iff₀ hK0).1 h3

namespace GenSys

variable {n : ℕ} [NeZero n] (sys : GenSys n)

theorem xMinus_eq_xPlus_of_rowSum_le (hp : 1 < sys.p)
    (hrow : ∀ i, sys.S sys.U i / sys.σ i ≤ sys.p ^ sys.p / (sys.p - 1) ^ (sys.p + 1)) :
    sys.xMinus = sys.xPlus := by
  obtain ⟨hbd, hFm, hFM, -⟩ := sys.extreme_limits_period2_and_bounds
  set m := sys.xMinus with hm
  set M := sys.xPlus with hM
  have hm0 : ∀ i, 0 < m i := fun i => lt_of_lt_of_le (sys.L_pos i) (hbd i).1
  have hM0 : ∀ i, 0 < M i := fun i => lt_of_lt_of_le (hm0 i) (hbd i).2.1
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ (fun i => M i / m i)
    Finset.univ_nonempty
  set R := M i0 / m i0 with hR
  have hRle : ∀ j, M j ≤ R * m j := fun j => (div_le_iff₀ (hm0 j)).1 (hi0 j (Finset.mem_univ j))
  by_contra hne
  have hR1 : 1 < R := by
    by_contra hle
    apply hne
    funext j
    refine le_antisymm (hbd j).2.1 ((hRle j).trans ?_)
    have := mul_le_mul_of_nonneg_right (not_lt.1 hle) (hm0 j).le
    linarith
  have hR0 : 0 < R := by linarith
  have hRp : 0 < R ^ sys.p := Real.rpow_pos_of_pos hR0 _
  set K := (1 - R / R ^ sys.p) * ((R ^ sys.p - 1) / (R ^ sys.p - R)) ^ (-sys.p) with hK
  have hS : ∀ j, sys.S M j ≤ R ^ sys.p * sys.S m j := by
    intro j
    unfold GenSys.S
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun k _ => ?_)
    have h1 : M k ^ sys.p ≤ R ^ sys.p * m k ^ sys.p := by
      rw [← Real.mul_rpow hR0.le (hm0 k).le]
      exact Real.rpow_le_rpow (hM0 k).le (hRle k) sys.hp.le
    calc sys.V j k * M k ^ sys.p ≤ sys.V j k * (R ^ sys.p * m k ^ sys.p) :=
          mul_le_mul_of_nonneg_left h1 (sys.hV j k)
      _ = R ^ sys.p * (sys.V j k * m k ^ sys.p) := by ring
  have hterm : ∀ j, M j ^ sys.p - R * m j ^ sys.p ≤ K * sys.U j ^ sys.p := by
    intro j
    have hσ := sys.hσ j
    have hSm := sys.S_nonneg hm0 j
    set t := sys.S m j / sys.σ j with ht
    have ht0 : 0 ≤ t := div_nonneg hSm hσ.le
    have hU0 := sys.U_pos j
    have hMj : M j = sys.U j * (1 + t)⁻¹ := by
      rw [← congrFun hFm j]
      unfold GenSys.F GenSys.U
      rw [ht]
      field_simp
    have hmj : sys.U j * (1 + R ^ sys.p * t)⁻¹ ≤ m j := by
      have h1 : sys.U j * (1 + R ^ sys.p * t)⁻¹ =
          sys.b j / (sys.σ j + R ^ sys.p * sys.S m j) := by
        unfold GenSys.U
        rw [ht]
        field_simp
      rw [h1, ← congrFun hFM j]
      unfold GenSys.F
      exact div_le_div_of_nonneg_left (sys.hb j).le
        (by linarith [sys.S_nonneg hM0 j]) (by linarith [hS j])
    have hc : 0 < 1 + R ^ sys.p * t := by positivity
    have h1t : 0 < 1 + t := by linarith
    have hUp : 0 ≤ sys.U j ^ sys.p := (Real.rpow_pos_of_pos hU0 _).le
    have e1 : M j ^ sys.p = sys.U j ^ sys.p * (1 + t) ^ (-sys.p) := by
      rw [hMj, Real.mul_rpow hU0.le (by positivity), Real.inv_rpow h1t.le, Real.rpow_neg h1t.le]
    have e2 : sys.U j ^ sys.p * (1 + R ^ sys.p * t) ^ (-sys.p) ≤ m j ^ sys.p := by
      rw [Real.rpow_neg hc.le, ← Real.inv_rpow hc.le, ← Real.mul_rpow hU0.le (by positivity)]
      exact Real.rpow_le_rpow (by positivity) hmj sys.hp.le
    have key := mul_le_mul_of_nonneg_left (two_point_ineq hp hR1 ht0) hUp
    have e3 := mul_le_mul_of_nonneg_left e2 hR0.le
    rw [e1]
    rw [← hK] at key
    nlinarith [key, e3]
  have hsum : sys.S M i0 - R * sys.S m i0 ≤ K * sys.S sys.U i0 := by
    unfold GenSys.S
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum (fun j _ => ?_)
    have := mul_le_mul_of_nonneg_left (hterm j) (sys.hV i0 j)
    nlinarith [this]
  have hrowi : sys.S M i0 - R * sys.S m i0 = (R - 1) * sys.σ i0 := by
    have h1 : M i0 = sys.b i0 / (sys.σ i0 + sys.S m i0) := (congrFun hFm i0).symm
    have h2 : m i0 = sys.b i0 / (sys.σ i0 + sys.S M i0) := (congrFun hFM i0).symm
    have d1 : 0 < sys.σ i0 + sys.S m i0 := by linarith [sys.hσ i0, sys.S_nonneg hm0 i0]
    have d2 : 0 < sys.σ i0 + sys.S M i0 := by linarith [sys.hσ i0, sys.S_nonneg hM0 i0]
    have hb := sys.hb i0
    have h3 : R * (sys.σ i0 + sys.S m i0) = sys.σ i0 + sys.S M i0 := by
      rw [hR, h1, h2]
      field_simp
    linarith
  have hK0 : 0 ≤ K := by
    have hPR : R < R ^ sys.p := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt hR1 hp
    have h1 : R / R ^ sys.p < 1 := (div_lt_one hRp).2 hPR
    have h2 : 0 < (R ^ sys.p - 1) / (R ^ sys.p - R) := div_pos (by linarith) (by linarith)
    exact mul_nonneg (by linarith) (Real.rpow_pos_of_pos h2 _).le
  have hσ0 := sys.hσ i0
  have hrow0 : sys.S sys.U i0 ≤
      sys.p ^ sys.p / (sys.p - 1) ^ (sys.p + 1) * sys.σ i0 := (div_le_iff₀ hσ0).1 (hrow i0)
  have hcrit := critical_lt hp hR1
  rw [← hK] at hcrit
  have h5 : (R - 1) * sys.σ i0 ≤
      (sys.p ^ sys.p / (sys.p - 1) ^ (sys.p + 1) * K) * sys.σ i0 := by
    calc (R - 1) * sys.σ i0 ≤ K * sys.S sys.U i0 := by rw [← hrowi]; exact hsum
      _ ≤ K * (sys.p ^ sys.p / (sys.p - 1) ^ (sys.p + 1) * sys.σ i0) :=
          mul_le_mul_of_nonneg_left hrow0 hK0
      _ = _ := by ring
  have h6 := mul_lt_mul_of_pos_right hcrit hσ0
  linarith

theorem globally_convergent_of_rowSum_le (hp : 1 < sys.p)
    (hrow : ∀ i, sys.S sys.U i / sys.σ i ≤ sys.p ^ sys.p / (sys.p - 1) ^ (sys.p + 1)) :
    ∃ x_star : Fin n → ℝ,
      (∀ i, 0 < x_star i) ∧ sys.F x_star = x_star ∧
      (∀ x0 : Fin n → ℝ, (∀ i, 0 < x0 i) →
        Tendsto (fun m => sys.F^[m] x0) atTop (nhds x_star)) :=
  sys.global_convergence_iff_extreme_limits_eq.2 (sys.xMinus_eq_xPlus_of_rowSum_le hp hrow)

theorem not_globally_convergent_of_rowSum_eq (hp : 1 < sys.p) {κ : ℝ}
    (hrow : ∀ i, sys.S sys.U i / sys.σ i = κ)
    (hκ : sys.p ^ sys.p / (sys.p - 1) ^ (sys.p + 1) < κ) :
    ¬ ∃ x_star : Fin n → ℝ,
      (∀ i, 0 < x_star i) ∧ sys.F x_star = x_star ∧
      (∀ x0 : Fin n → ℝ, (∀ i, 0 < x0 i) →
        Tendsto (fun m => sys.F^[m] x0) atTop (nhds x_star)) := by
  rw [sys.global_convergence_iff_extreme_limits_eq]
  intro heq
  obtain ⟨-, hFm, -, hper⟩ := sys.extreme_limits_period2_and_bounds
  have hpm : 0 < (sys.p - 1) ^ (sys.p + 1) := Real.rpow_pos_of_pos (by linarith) _
  have hκ0 : 0 < κ := lt_trans (div_pos (Real.rpow_pos_of_pos sys.hp _) hpm) hκ
  obtain ⟨a, c, ha, hac, h1, h2⟩ :=
    (DivNormPgt1.n1_period2_global_iff (b := 1) (σ := 1) (v := κ) (p := sys.p)
      one_pos one_pos hκ0 hp).2 (by
        rw [Real.one_rpow, Real.one_rpow, mul_one, one_mul]
        exact (div_lt_iff₀ hpm).1 hκ)
  have hF : ∀ s r : ℝ, 0 < s → DivNormPgt1.F1 1 1 κ sys.p s = r →
      sys.F (fun j => sys.U j * s) = fun j => sys.U j * r := by
    intro s r hs hr
    funext i
    have hσ := sys.hσ i
    have hSU : sys.S (fun j => sys.U j * s) i = κ * sys.σ i * s ^ sys.p := by
      have h0 : sys.S sys.U i = κ * sys.σ i := by rw [← hrow i]; field_simp
      rw [← h0]
      unfold GenSys.S
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Real.mul_rpow (sys.U_pos j).le hs.le]
      ring
    have hd : 0 < 1 + κ * s ^ sys.p := by
      have := Real.rpow_pos_of_pos hs sys.p
      positivity
    unfold GenSys.F
    rw [hSU, ← hr]
    unfold DivNormPgt1.F1 GenSys.U
    field_simp
  have hc : 0 < c := ha.trans hac
  have hya := hF a c ha h1
  have hyc := hF c a hc h2
  have hpos : ∀ i, 0 < (fun j => sys.U j * a) i := fun i => mul_pos (sys.U_pos i) ha
  have hb := hper _ hpos (by rw [sys.F2_def, hya, hyc])
  have hy : (fun j => sys.U j * a) = sys.xMinus := by
    funext i
    refine le_antisymm ?_ (hb i).1
    rw [heq]
    exact (hb i).2
  rw [hy, hFm, ← heq, ← hy] at hya
  have := congrFun hya 0
  have hU := sys.U_pos 0
  exact absurd (mul_left_cancel₀ hU.ne' this) hac.ne

end GenSys

end DivNormSandwichAndRefutation
