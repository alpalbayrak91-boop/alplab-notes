import CentersBound
import CentersAverage

/-! Consequences of the simultaneous cut bound for arbitrary covers.
The cut theorem is supplied through the explicit hypothesis CoverPrinciple.
No connectedness hypothesis is needed for the transfer. -/

namespace Terminals

open SimpleGraph Centers
variable {V : Type*} {G : SimpleGraph V}

/-- Input expected from the graph-theoretic construction. -/
def CoverPrinciple (G : SimpleGraph V) : Prop :=
  ∀ C : Set V, G.IsVertexCover C → ∀ h : ℕ,
    (∀ T : Finset V, (↑T : Set V) ⊆ C → G.IsIndepSet T → T.card ≤ h) →
    Dom G Set.univ 3 (3*(h-1))

/-- The order-independent terminal parameters are natural numbers.
The quotient in the numerator is natural division. -/
noncomputable def balancedFactor (k : ℕ) : ℝ :=
  2 * ((k^2 / 4 : ℕ) : ℝ) / ((k : ℝ)*((k : ℝ)-1))

/-- Mean distance over ordered pairs of distinct terminals. The diagonal is zero. -/
noncomputable def terminalAverage (G : SimpleGraph V) (S : Finset V) : ℝ :=
  (∑ x ∈ S, ∑ y ∈ S, (G.dist x y : ℝ)) / ((S.card : ℝ)*((S.card : ℝ)-1))

theorem Dom.terminal_average {h : ℕ} (H : Dom G Set.univ 3 (3*(h-1)))
    (S : Finset V) (hcard : 2 ≤ S.card) :
    terminalAverage G S ≤ 3 + 3 * ((h-1 : ℕ) : ℝ) * balancedFactor S.card := by
  simpa only [terminalAverage, balancedFactor, Nat.cast_mul, Nat.cast_ofNat] using
    H.average S hcard (Set.subset_univ _)

variable [Finite V]

/-- Minimize over all covers. -/
theorem CoverPrinciple.at_min (H : CoverPrinciple G) :
    Dom G Set.univ 3 (3*(coverMin G-1)) := by
  obtain ⟨C, hc, heq⟩ := exists_min_cover G
  apply H C hc
  intro T ht hf
  exact (card_le_induced ht hf).trans heq.le

/-- Transfer to the difference between the bipartite and independence numbers. -/
theorem CoverPrinciple.at_gap (H : CoverPrinciple G) :
    Dom G Set.univ 3 (3*(bipartiteOrder G-G.indepNum-1)) := by
  have hh := coverMin_le_gap G
  exact H.at_min.pad (by omega)

theorem CoverPrinciple.average_min (H : CoverPrinciple G) (S : Finset V) (hcard : 2 ≤ S.card) :
    terminalAverage G S ≤ 3 + 3 * ((coverMin G-1 : ℕ) : ℝ) * balancedFactor S.card :=
  H.at_min.terminal_average S hcard

theorem CoverPrinciple.average_gap (H : CoverPrinciple G) (S : Finset V) (hcard : 2 ≤ S.card) :
    terminalAverage G S ≤ 3 + 3 * ((bipartiteOrder G-G.indepNum-1 : ℕ) : ℝ) *
      balancedFactor S.card :=
  H.at_gap.terminal_average S hcard

#print axioms CoverPrinciple.at_min
#print axioms CoverPrinciple.at_gap
#print axioms CoverPrinciple.average_min
#print axioms CoverPrinciple.average_gap
end Terminals
