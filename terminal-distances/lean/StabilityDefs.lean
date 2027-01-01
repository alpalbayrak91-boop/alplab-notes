import Main
import CentersAttain

/-! Quantitative stability for compatible terminal cuts. All sums use
unordered pairs, implemented as half the sum over ordered distinct pairs.
The cut list may repeat. The graph-to-list hypotheses are explicit. -/

namespace Terminals.Stability
open SimpleGraph TerminalLaw Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical
universe u
variable {V : Type u}

def laminar (S : Finset V) (cuts : List (V → Bool)) : Prop :=
  ∀ f ∈ cuts, ∀ g ∈ cuts, ∃ i j : Bool, ∀ x ∈ S, f x = i → g x = j

def K (k : ℕ) : ℝ := ((k^2 / 4 : ℕ) : ℝ)
def W (k : ℕ) : ℝ := (k:ℝ)*(k-1:ℝ)/2

def deficit (G : SimpleGraph V) (S : Finset V) (h : ℕ) : ℝ :=
  3*W S.card + 3*((h:ℝ)-1)*K S.card -
    (∑ x ∈ S, ∑ y ∈ S, (G.dist x y : ℝ))/2

def loss (S : Finset V) (f : V → Bool) : ℝ :=
  K S.card - ((S.filter (fun x => f x = true)).card:ℝ) *
    ((S.filter (fun x => ¬f x = true)).card:ℝ)

def shore (S : Finset V) (f : V → Bool) (i : Bool) :=
  S.filter (fun x => f x = i)

def Good (S : Finset V) (δ : ℝ) (f : V → Bool) : Prop :=
  ∀ i, ((S.card/2:ℕ):ℝ) - S.card * δ ≤ ((shore S f i).card:ℝ)

def goodCuts (S : Finset V) (δ : ℝ) (cuts : List (V → Bool)) :=
  cuts.filter (fun f => decide (Good S δ f))

def steps (cuts : List (V → Bool)) (x y : V) : ℝ :=
  (cuts.map (fun f => sep f x y)).sum

def Groups (G : SimpleGraph V) (S : Finset V) (h : ℕ) (δ : ℝ) : Prop :=
  ∃ A B : Finset V, A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧
    ((S.card/2:ℕ):ℝ) - S.card * δ ≤ (A.card:ℝ) ∧
    ((S.card/2:ℕ):ℝ) - S.card * δ ≤ (B.card:ℝ) ∧
    (∀ x ∈ A, ∀ y ∈ A, (G.dist x y:ℝ) ≤ 4 + 3*h*δ/4) ∧
    (∀ x ∈ B, ∀ y ∈ B, (G.dist x y:ℝ) ≤ 4 + 3*h*δ/4) ∧
    (∀ x ∈ A, ∀ y ∈ B, 3*(h:ℝ) - 13 - 3*h*δ ≤ (G.dist x y:ℝ))

end
end Terminals.Stability
