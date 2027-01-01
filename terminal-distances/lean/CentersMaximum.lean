import Main
import CentersAttain

/-! Exact maximum terminal average with arbitrary finite ambient order.
Each class is specified by an upper bound on one graph invariant.
One connected graph simultaneously attains equality for both classes. -/

namespace Terminals
open Centers

theorem sharp_terminal_max (m k : ℕ) (hk : 2 ≤ k) :
    (∀ (V : Type) [Nontrivial V] [Finite V] (G : SimpleGraph V),
       G.Connected → (coverMin G ≤ m+1 ∨ bipartiteOrder G - G.indepNum ≤ m+1) →
       ∀ S : Finset V, S.card = k →
         terminalAverage G S ≤ 3 + 3*(m:ℝ)*balancedFactor k) ∧
    (∃ V : Type, ∃ G : SimpleGraph V, Nontrivial V ∧ Finite V ∧ G.Connected ∧
       coverMin G = m+1 ∧ bipartiteOrder G - G.indepNum = m+1 ∧
       ∃ S : Finset V, S.card = k ∧
         terminalAverage G S = 3 + 3*(m:ℝ)*balancedFactor k) := by
  refine ⟨?_, sharp_average m k hk⟩
  intro V _ _ G conn h S hs
  have hmin : coverMin G ≤ m+1 := h.elim id fun e => (coverMin_le_gap G).trans e
  have d : Dom G Set.univ 3 (3*((m+1)-1)) := (simultaneous conn).at_min.pad (by omega)
  have t := d.terminal_average (h:=m+1) S (by omega)
  simpa only [hs, Nat.add_sub_cancel] using t

#print axioms sharp_terminal_max
end Terminals
