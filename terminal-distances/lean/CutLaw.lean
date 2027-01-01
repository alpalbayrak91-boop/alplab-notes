import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/- Finite laws on cuts. P indexes unordered terminal pairs, which can
   also be selected or repeated. The existence of the separating law
   is a separate graph-theoretic assertion. -/
namespace TerminalLaw
open Finset
set_option autoImplicit false
universe u v w
variable {V : Type u} {P : Type v} {A : Type w}
def sep (U : V → Bool) (x y : V) : ℝ := if U x = U y then 0 else 1

/-- Average a simultaneous domination certificate against arbitrary
nonnegative demands. The bound M can be any upper bound on cut value. -/
theorem weighted (pairs : Finset P) (states : Finset A)
    (x y : P → V) (w d : P → ℝ) (U : A → V → Bool)
    (p : A → ℝ) (a c M : ℝ)
    (hw : ∀ i ∈ pairs, 0 ≤ w i) (hp : ∀ j ∈ states, 0 ≤ p j)
    (prob : ∑ j ∈ states, p j = 1) (hc : 0 ≤ c)
    (bound : ∀ L : V → Bool, ∑ i ∈ pairs, w i * sep L (x i) (y i) ≤ M)
    (dom : ∀ i ∈ pairs, d i ≤ a + c * ∑ j ∈ states, p j * sep (U j) (x i) (y i)) :
    ∑ i ∈ pairs, w i * d i ≤ a * (∑ i ∈ pairs, w i) + c * M := by
  let f (i : P) (j : A) := sep (U j) (x i) (y i)
  have cut : ∑ j ∈ states, p j * (∑ i ∈ pairs, w i * f i j) ≤ M := by
    calc
      _ ≤ ∑ j ∈ states, p j * M := Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (bound (U j)) (hp j hj)
      _ = M := by rw [← Finset.sum_mul, prob, one_mul]
  calc
    _ ≤ ∑ i ∈ pairs, w i * (a + c * ∑ j ∈ states, p j * f i j) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (dom i hi) (hw i hi)
    _ = a * (∑ i ∈ pairs, w i) + c *
         ∑ j ∈ states, p j * (∑ i ∈ pairs, w i * f i j) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      · rw [Finset.sum_comm (s:=states)]
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left cut hc)

/-- The transfer to graphs with gap g uses c=3(g−1), a=3. -/
theorem complete_demands (pairs : Finset P) (states : Finset A)
    (x y : P → V) (d : P → ℝ) (U : A → V → Bool)
    (p : A → ℝ) (g K : ℝ)
    (hp : ∀ j ∈ states, 0 ≤ p j) (prob : ∑ j ∈ states, p j = 1) (hg : 1 ≤ g)
    (cut : ∀ L : V → Bool, ∑ i ∈ pairs, sep L (x i) (y i) ≤ K)
    (dom : ∀ i ∈ pairs, d i ≤ 3 + (3*(g-1))*∑ j ∈ states, p j*sep (U j) (x i) (y i)) :
    ∑ i ∈ pairs, d i ≤ 3 * (pairs.card : ℝ) + (3*(g-1))*K := by
  have hc : (0 : ℝ) ≤ 3*(g-1) := mul_nonneg (by norm_num) (sub_nonneg.mpr hg)
  have b := weighted pairs states x y (fun _ => 1) d U p 3 _ K
    (fun _ _ => zero_le_one) hp prob hc (by simpa using cut) dom
  simpa using b
#print axioms weighted
#print axioms complete_demands
end TerminalLaw
