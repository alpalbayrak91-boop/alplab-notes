import ThreeMean
import CentersCoverFour
import BudgetMax
/-! Global extremal statement for every k ≥ 2 and q ≥ 1 with
    k ≤ 4 or q ≤ 3. Sharp even with all global degree maxima marked. -/
namespace Centers.Cover
open SimpleGraph Centers.Four Terminals TerminalLaw Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {C : Set V} {S : Finset V}

lemma by_diameter (conn : G.Connected) {q : ℕ} (hc : G.IsVertexCover C)
    (cap : Capacity G C (q+1)) (hk : 2 ≤ S.card)
    (hp : ∀ x ∈ S, IsPeak G x) :
    terminalAverage G S ≤ 1 + 3*(q:ℝ) := by
  have K := constant_upper G S (1+3*(q:ℝ)) (by
    intro x hx y hy xy
    have H := (peak_pair hc conn cap (hp x hx) (hp y hy) xy).1
    exact_mod_cast (show G.dist x y ≤ 1+3*q by omega))
  rw [card_offDiag_real,sum_offDiag_eq S (fun x y => (G.dist x y:ℝ)) (by simp)] at K
  have hk' : (2:ℝ) ≤ S.card := by exact_mod_cast hk
  unfold terminalAverage
  exact (div_le_iff₀ (mul_pos (by linarith : 0 < (S.card:ℝ)) (by linarith : 0 < (S.card:ℝ)-1))).mpr K

theorem regime (conn : G.Connected) {m : ℕ} (cap : coverMin G ≤ m+1)
    (hk : 2 ≤ S.card) (range0 : m ≤ 2 ∨ S.card ≤ 4) (hp : ∀ x ∈ S, IsPeak G x) :
    terminalAverage G S ≤ 1 + 3*(m:ℝ)*balancedFactor S.card := by
  classical
  obtain ⟨C,hc,mx⟩ := min_witness G
  have lim : Capacity G C (m+1) := fun _ h i => (mx _ h i).trans cap
  have one := by_diameter conn hc lim hk hp
  rcases range0 with a|a
  · rcases (show m=0 ∨ m=1 ∨ m=2 by omega) with z|z|z
    · subst m;simpa using one
    · subst m;simpa using (h_two conn hc lim hk (fun x hx _ => hp x hx)).1
    · subst m;norm_num
      exact (h_three conn hc lim hk (fun x hx _ => hp x hx)).1
  by_cases two : S.card=2
  · rw [two]
    norm_num [balancedFactor]
    linarith
  have avg := local_peak_average hc conn lim (show 3 ≤ S.card by omega) hp
  have factor : balancedFactor S.card = 2/3 := by
    rcases (show S.card=3 ∨ S.card=4 by omega) with z|z <;> rw [z] <;> norm_num [balancedFactor]
  rw [factor]
  push_cast at avg
  linarith

theorem exact_peak_bound (m k : ℕ) (hk : 2 ≤ k) (reg : m ≤ 2 ∨ k ≤ 4) :
    (∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      G.Connected → (coverMin G ≤ m+1 ∨ bipartiteOrder G - G.indepNum ≤ m+1) →
      ∀ S : Finset V, S.card=k → (∀ x ∈ S, IsPeak G x) →
        terminalAverage G S ≤ 1 + 3*(m:ℝ)*balancedFactor k) ∧
    ∃ V : Type, ∃ G : SimpleGraph V, ∃ (_ : Fintype V) (_ : DecidableRel G.Adj),
    Nontrivial V ∧ G.Connected ∧
    coverMin G = m+1 ∧ bipartiteOrder G - G.indepNum = m+1 ∧
    ∃ S : Finset V, S.card = k ∧
      (∀ x, x ∈ S ↔ G.degree x = G.maxDegree) ∧
      (∀ x ∈ S, IsPeak G x) ∧
      (∃ C : Set V, G.IsVertexCover C ∧ (G.induce C).indepNum = m+1 ∧ (↑S : Set V) ⊆ C) ∧
      terminalAverage G S = 1 + 3*(m:ℝ)*balancedFactor k := by
  refine ⟨?_,STBudget.sharp_maximum_average m k hk⟩
  intro V G _ _ conn cap S e hp
  subst k
  exact regime conn (cap.elim id (fun b => (coverMin_le_gap G).trans b)) hk reg hp

#print axioms regime
#print axioms exact_peak_bound
end
end Centers.Cover
