import Main
import StabilityDefs

/-! Reduction from the two ordered-pair cost estimates to the defect budget.
The strict alternative retains the integrality of the short-edge saving. -/
namespace Terminals.STBudget
open SimpleGraph TerminalLaw Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
universe u
variable {V : Type u}

def dist (G : SimpleGraph V) (S : Finset V) : ℝ :=
  ∑ i ∈ S.offDiag, (G.dist i.1 i.2 : ℝ)

def cutscore (S : Finset V) (f : V → Bool) : ℝ :=
  ∑ i ∈ S.offDiag, sep f i.1 i.2

theorem score_eq (S : Finset V) (f : V → Bool) :
    cutscore S f + 2 * Stability.loss S f = 2 * Stability.K S.card := by
  unfold cutscore Stability.loss
  rw [sum_offDiag_eq S (sep f) (by intro x; simp [sep]), sep_sum_eq]
  ring

theorem list_score (S : Finset V) (L : List (V → Bool)) :
    (L.map (cutscore S)).sum + 2 * (L.map (Stability.loss S)).sum =
    2 * (L.length:ℝ) * Stability.K S.card := by
  induction L with
  | nil => simp
  | cons f L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith only [ih, score_eq S f]

theorem deficit_eq (G : SimpleGraph V) (S : Finset V) (h : ℕ) :
    2 * Stability.deficit G S h =
    3 * (S.offDiag.card:ℝ) + 3 * ((h:ℝ)-1) * (2 * Stability.K S.card) - dist G S := by
  unfold Stability.deficit Stability.W dist
  rw [card_offDiag_real, sum_offDiag_eq S (fun x y => (G.dist x y : ℝ)) (by simp)]
  ring

/-- Twice the complete-graph cut capacity strictly exceeds half the ordered pair count. -/
theorem strict_card (S : Finset V) (hk : 4 ≤ S.card) :
    (S.offDiag.card:ℝ) < 4 * Stability.K S.card := by
  rw [card_offDiag_real]
  have h : (4:ℝ) ≤ S.card := by exact_mod_cast hk
  have hc : (S.card:ℝ)^2 ≤ 4 * Stability.K S.card + 3 := by
    unfold Stability.K
    exact_mod_cast (show S.card^2 ≤ 4 * (S.card^2/4) + 3 by omega)
  nlinarith only [hc,h]

/-- Short-edge branch. The strict comparison is useful for equality cases. -/
theorem budget_four (G : SimpleGraph V) (S : Finset V) (h : ℕ)
    (L : List (V → Bool)) (hk : 4 ≤ S.card) (hh : 1 ≤ h) (_hl : L.length < h)
    {b : ℕ} (hcost : dist G S ≤ 4*(S.offDiag.card:ℝ) +
    ((b:ℝ)-2*(L.length:ℝ))*(2*Stability.K S.card) + 2*(L.map (cutscore S)).sum)
    (hs : b+2 ≤ 3*(h-1)) (hhigh : b ≤ 3*L.length) :
    ((h:ℝ)-1-L.length)*Stability.K S.card + 2*(L.map (Stability.loss S)).sum <
      Stability.deficit G S h := by
  have hsave : (b:ℝ) + 4 ≤ 2*h + (L.length:ℝ) := by
    exact_mod_cast (show b+4 ≤ 2*h+L.length by omega)
  have nonneg : 0 ≤ Stability.K S.card := Nat.cast_nonneg _
  have zm := mul_le_mul_of_nonneg_right hsave nonneg
  linarith only [deficit_eq G S h, strict_card S hk, list_score S L, hcost, zm]

/-- Ordered-pair cost estimates of the two graph constructions imply the
    unordered stability budget without any division by the number of cuts. -/
theorem budget (G : SimpleGraph V) (S : Finset V) (h : ℕ)
    (L : List (V → Bool)) (hk : 4 ≤ S.card) (hh : 1 ≤ h) (hl : L.length < h)
    (hcost : (L.length + 1 = h ∧ dist G S ≤
        3*(S.offDiag.card:ℝ) + (3*((h:ℝ)-1)-2*(L.length:ℝ))*(2*Stability.K S.card) +
        2*(L.map (cutscore S)).sum) ∨
      ∃ b : ℕ, dist G S ≤ 4*(S.offDiag.card:ℝ) +
        ((b:ℝ)-2*(L.length:ℝ))*(2*Stability.K S.card) + 2*(L.map (cutscore S)).sum ∧
        b+2 ≤ 3*(h-1) ∧ 2*L.length ≤ b ∧ b ≤ 3*L.length) :
    ((h:ℝ)-1-L.length)*Stability.K S.card + 2*(L.map (Stability.loss S)).sum ≤
      Stability.deficit G S h := by
  rcases hcost with ⟨hlong,hd⟩ | ⟨b,hd,hs,_,hhb⟩
  · have eq : (h:ℝ)-1-L.length=0 := by
      rw [← hlong, Nat.cast_add, Nat.cast_one]
      ring
    rw [eq, zero_mul, zero_add]
    linarith only [deficit_eq G S h, list_score S L, hd]
  · exact (budget_four G S h L hk hh hl hd hs hhb).le

#print axioms score_eq
#print axioms list_score
#print axioms deficit_eq
#print axioms strict_card
#print axioms budget_four
#print axioms budget
end
end Terminals.STBudget
