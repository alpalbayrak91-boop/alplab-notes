import Mix
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Ordered terminal pairs. The diagonal is removed before summing the
constant offset. The exact finite cut maximum uses natural division. -/

namespace TerminalLaw

open Finset
variable {V A : Type*}

/-- A zero diagonal allows direct passage from ordered distinct pairs to an iterated sum. -/
theorem sum_offDiag_eq (S : Finset V) (d : V → V → ℝ) (hd : ∀ x, d x x = 0) :
    (∑ i ∈ S.offDiag, d i.1 i.2) = ∑ x ∈ S, ∑ y ∈ S, d x y := by
  classical
  have hz : (∑ i ∈ S.diag, d i.1 i.2) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [(mem_diag.mp hi).2, hd]
  rw [← sum_product' S S d, ← S.diag_union_offDiag, sum_union S.disjoint_diag_offDiag,
    hz, zero_add]

/-- A cut with side sizes r and s separates exactly 2rs ordered pairs. -/
theorem sep_sum_eq (S : Finset V) (L : V → Bool) :
    (∑ x ∈ S, ∑ y ∈ S, sep L x y) =
      2 * ((S.filter (fun x => L x = true)).card : ℝ) *
        ((S.filter (fun x => ¬L x = true)).card : ℝ) := by
  let A := S.filter (fun x => L x = true)
  let B := S.filter (fun x => ¬L x = true)
  have hr (x : V) : (∑ y ∈ S, sep L x y) =
      if L x = true then (B.card : ℝ) else (A.card : ℝ) := by
    by_cases h : L x = true
    · rw [ite_eq_left h]
      unfold B
      rw [← sum_boole]
      apply sum_congr rfl
      intro y _
      cases k : L y <;> simp [sep, h, k]
    · rw [ite_eq_right h]
      unfold A
      rw [← sum_boole]
      apply sum_congr rfl
      intro y _
      cases k : L y <;> simp [sep, Bool.eq_false_iff.mpr h, k]
  simp_rw [hr]
  rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  unfold A B
  ring

/-- Natural division gives the exact floor, even when the order is odd. -/
theorem product_le_quarter_sq (x y : ℕ) : x*y ≤ (x+y)^2 / 4 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  have h : ((x:ℝ)*y)*4 ≤ ((x:ℝ)+y)^2 := by
    nlinarith [sq_nonneg ((x:ℝ) - y)]
  exact_mod_cast h

theorem sep_sum_le (S : Finset V) (L : V → Bool) :
    (∑ x ∈ S, ∑ y ∈ S, sep L x y) ≤ 2 * ((S.card^2 / 4 : ℕ) : ℝ) := by
  rw [sep_sum_eq, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have h := product_le_quarter_sq (S.filter (fun x => L x = true)).card
    (S.filter (fun x => ¬L x = true)).card
  rw [card_filter_add_card_filter_not] at h
  exact_mod_cast h

theorem sep_offDiag_le (S : Finset V) (L : V → Bool) :
    (∑ i ∈ S.offDiag, sep L i.1 i.2) ≤ 2 * ((S.card^2 / 4 : ℕ) : ℝ) := by
  rw [sum_offDiag_eq S (sep L) (by intro x; simp [sep])]
  exact sep_sum_le S L

theorem card_offDiag_real (S : Finset V) :
    (S.offDiag.card : ℝ) = (S.card : ℝ)*((S.card : ℝ)-1) := by
  have hc : S.card ≤ S.card * S.card := by
    by_cases h : S.card = 0
    · simp [h]
    · exact Nat.le_mul_of_pos_right _ (by omega)
  rw [offDiag_card, Nat.cast_sub hc, Nat.cast_mul]
  ring

/-- Average a summed bound over ordered distinct terminals. -/
theorem average_of_sum (S : Finset V) (hcard : 2 ≤ S.card) {D a b : ℝ}
    (hs : D ≤ a * (S.offDiag.card : ℝ) + b * (2 * ((S.card^2 / 4 : ℕ) : ℝ))) :
    D / ((S.card : ℝ)*((S.card : ℝ)-1)) ≤
      a + b * (2 * ((S.card^2 / 4 : ℕ) : ℝ) / ((S.card : ℝ)*((S.card : ℝ)-1))) := by
  have hcard' : (2 : ℝ) ≤ S.card := by exact_mod_cast hcard
  have hpos : (0 : ℝ) < (S.card : ℝ)*((S.card : ℝ)-1) :=
    mul_pos (by linarith) (by linarith)
  rw [card_offDiag_real] at hs
  rw [div_le_iff₀ hpos, add_mul, mul_assoc b, div_mul_cancel₀ _ hpos.ne']
  exact hs

/-- Specialization of complete demands, retaining the zero diagonal of the distance. -/
theorem ordered_average (S : Finset V) (hcard : 2 ≤ S.card) (states : Finset A)
    (d : V → V → ℝ) (U : A → V → Bool) (p : A → ℝ) (g : ℝ)
    (hp : ∀ j ∈ states, 0 ≤ p j) (prob : ∑ j ∈ states, p j = 1) (hg : 1 ≤ g)
    (hd : ∀ x, d x x = 0)
    (dom : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      d x y ≤ 3 + 3*(g-1)*∑ j ∈ states, p j*sep (U j) x y) :
    (∑ x ∈ S, ∑ y ∈ S, d x y) / ((S.card : ℝ)*((S.card : ℝ)-1)) ≤
      3 + 3*(g-1) * (2 * ((S.card^2 / 4 : ℕ) : ℝ) / ((S.card : ℝ)*((S.card : ℝ)-1))) := by
  apply average_of_sum S hcard
  rw [← sum_offDiag_eq S d hd]
  refine complete_demands S.offDiag states Prod.fst Prod.snd
    (fun i => d i.1 i.2) U p g _ hp prob hg (sep_offDiag_le S) ?_
  intro i hi
  obtain ⟨hx, hy, hxy⟩ := mem_offDiag.mp hi
  exact dom i.1 hx i.2 hy hxy

#print axioms sep_sum_le
#print axioms ordered_average
end TerminalLaw

namespace Terminals

open SimpleGraph TerminalLaw Finset
variable {V : Type*} {G : SimpleGraph V} {A : Set V} {a b : ℕ}

/-- A mixture of total mass b contributes at most b times the cut maximum.
This version avoids division by b and includes b = 0. -/
theorem Mix.sum_offDiag_le (P : Mix V) (S : Finset V) :
    (∑ i ∈ S.offDiag, P.val i.1 i.2) ≤ P.mass * (2 * ((S.card^2 / 4 : ℕ) : ℝ)) := by
  unfold Mix.val Mix.mass
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun u _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sep_offDiag_le S (P.bit u)) (P.pos u)

/-- Summing over ordered pairs with the diagonal removed before paying the offset. -/
theorem Dom.ordered_sum (h : Dom G A a b) (S : Finset V) (hsub : (↑S : Set V) ⊆ A) :
    (∑ x ∈ S, ∑ y ∈ S, (G.dist x y : ℝ)) ≤
      (a : ℝ) * (S.offDiag.card : ℝ) + (b : ℝ) * (2 * ((S.card^2 / 4 : ℕ) : ℝ)) := by
  obtain ⟨P, hm, hd⟩ := h
  rw [← sum_offDiag_eq S (fun x y => (G.dist x y : ℝ)) (by simp)]
  calc
    _ ≤ ∑ i ∈ S.offDiag, ((a : ℝ) + P.val i.1 i.2) := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hx, hy, _⟩ := mem_offDiag.mp hi
      exact hd i.1 (hsub hx) i.2 (hsub hy)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_comm _ (a : ℝ)]
      exact add_le_add le_rfl (by rw [← hm]; exact P.sum_offDiag_le S)

/-- Terminal average with the exact balanced bipartition factor. -/
theorem Dom.average (h : Dom G A a b) (S : Finset V) (hcard : 2 ≤ S.card)
    (hsub : (↑S : Set V) ⊆ A) :
    (∑ x ∈ S, ∑ y ∈ S, (G.dist x y : ℝ)) / ((S.card : ℝ)*((S.card : ℝ)-1)) ≤
      (a:ℝ) + (b:ℝ) * (2 * ((S.card^2 / 4 : ℕ) : ℝ) / ((S.card : ℝ)*((S.card : ℝ)-1))) :=
  average_of_sum S hcard (h.ordered_sum S hsub)

#print axioms Mix.sum_offDiag_le
#print axioms Dom.average
end Terminals
