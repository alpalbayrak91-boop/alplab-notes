import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Elementary components of the proposed explicit Sundaram bound.
The character formulas, estimates of infinite products and branching
arguments are NOT assumed to have been formalized by this file. -/
namespace SundaramArithmetic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

/-- Sum of the expected prefix products of a uniformly shuffled sign string,
    including the empty product. t counts signs and j counts minus signs. -/
def shuffleValue : ℕ → ℕ → ℝ
| 0, _ => 1
| t+1, j => 1 + ((t:ℝ)+1-j)/(t+1) * shuffleValue t j -
                (j:ℝ)/(t+1) * shuffleValue t (j-1)

theorem prefix_formula (t j : ℕ) (h : j ≤ t) :
    shuffleValue t j = if j%2 = 0 then ((t:ℝ)+1)/(j+1) else 0 := by
  induction t generalizing j with
  | zero =>
    have e : j=0 := by omega
    simp [e,shuffleValue]
  | succ t ih =>
    rw [shuffleValue, Nat.cast_add, Nat.cast_one]
    have ht : (t:ℝ)+1 ≠ 0 := by linarith [Nat.cast_nonneg (α:=ℝ) t]
    cases j with
    | zero =>
      rw [ih 0 (by omega)]
      simp [ht];ring
    | succ j =>
      rw [Nat.succ_sub_one,ih j (by omega)]
      push_cast
      by_cases q : j=t
      · subst j
        by_cases p : t%2=0
        · rw [ite_eq_left p, ite_eq_right (show ¬(t+1)%2=0 by omega)]
          field_simp
          ring
        · rw [ite_eq_right p, ite_eq_left (show (t+1)%2=0 by omega)]
          have ht' : (t:ℝ)+1+1 ≠ 0 := by linarith [Nat.cast_nonneg (α:=ℝ) t]
          field_simp
          ring
      rw [ih (j+1) (by omega)]
      push_cast
      have hj : (j:ℝ)+1 ≠ 0 := by linarith [Nat.cast_nonneg (α:=ℝ) j]
      have hj' : (j:ℝ)+1+1 ≠ 0 := by linarith [Nat.cast_nonneg (α:=ℝ) j]
      by_cases p : j%2=0
      · simp only [ite_eq_left p, ite_eq_right (show ¬(j+1)%2=0 by omega)]
        field_simp
        ring
      · simp only [ite_eq_right p, ite_eq_left (show (j+1)%2=0 by omega)]
        field_simp
        ring

theorem prefix_nonneg (t j : ℕ) (h : j ≤ t) : 0 ≤ shuffleValue t j := by
  rw [prefix_formula t j h]
  split
  · exact div_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) t])
      (by linarith [Nat.cast_nonneg (α:=ℝ) j])
  exact le_rfl

/-- The growth step needed for a strict identity minimum on the row strip. -/
theorem growth5 (i n x y : ℝ) (lo : 1 ≤ i) (_hx : 0 ≤ x) (hy : 0 ≤ y)
    (big : (6*i+55)*i + 60 ≤ n*i)
    (first : n-i+1 ≤ x*(i+2*y))
    (second : i*x ≤ (i+1)*y + 1) : 5 ≤ y := by
  by_contra! lt
  have ip : 0 < i := by linarith
  have aux : i*x < 5*i + 6 := by nlinarith
  have lower := mul_le_mul_of_nonneg_left first ip.le
  have upper := mul_lt_mul_of_pos_right aux (show 0 < i + 2*y by linarith)
  have upper' := mul_lt_mul_of_pos_left lt (show 0 < 5*i+6 by linarith)
  linarith only [lower,upper,upper',big]

theorem strip_range (n k i : ℕ) (_hk : 2 ≤ k) (hn : 216 ≤ n ∨ (200 ≤ n ∧ k ≤ 8)) (hnk : 8*k ≤ n)
    (hi : 1 ≤ i) (hik : i < k) : (6*i+55)*i + 60 ≤ n*i := by
  by_cases p : i ≤ 10
  · nlinarith [Nat.mul_le_mul_right i (show 6*i+55+60 ≤ n by omega)]
  by_cases mid : i ≤ 19
  · have q : 6*i+55+6 ≤ n := by omega
    have low : 11 ≤ i := by omega
    nlinarith [Nat.mul_le_mul_right i q]
  have h : 6*i+55+3 ≤ n := by omega
  have twenty : 20 ≤ i := by omega
  nlinarith [Nat.mul_le_mul_right i h]

theorem row_minimum (S H d : ℝ) (hd : 0 < d) (h1 : 7*d ≤ 4*H)
    (h2 : (588:ℝ)*H ≤ 1000*S) : d < S := by linarith

theorem sign_block (n m : ℝ) (hn : 10^10 ≤ n) (hm : 124*n ≤ 125*m)
    (x : ℝ) (hx : x*(m-1) ≤ ((875/992:ℝ)^2+(117/992:ℝ)^2)*m) :
    (1+x)/2 ≤ 897/1000 := by
  by_contra! he
  have H := mul_lt_mul_of_pos_right he (show 0 < m-1 by linarith)
  norm_num at hx
  linarith

theorem collision_step (θ E K : ℝ)
    (t : 0 ≤ θ) (ht : θ ≤ 1.134) (_e : 0 ≤ E) (he : E ≤ 0.665)
    (hk : K ≤ θ * (1 + E*4.65)) : K ≤ 4.65 := by
  have p := mul_le_mul_of_nonneg_left he t
  linarith

theorem interior_margin (S model error large tail : ℝ)
    (p : 1-(0.885:ℝ)^2 ≤ model)
    (e : error ≤ 0.193) (a : large ≤ 0.0001) (b : tail ≤ 0.0001)
    (red : model-error-large-tail ≤ S) : 0.023 < S := by linarith

#print axioms prefix_formula
#print axioms prefix_nonneg
#print axioms growth5
#print axioms strip_range
#print axioms row_minimum
#print axioms sign_block
#print axioms collision_step
#print axioms interior_margin
end
end SundaramArithmetic
