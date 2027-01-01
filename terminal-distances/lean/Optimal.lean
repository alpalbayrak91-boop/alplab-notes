import Main
import CentersSharp

/-! Exactness for arbitrary nonnegative demands, with the ambient order free.
Every edge index represents a pair of different labels; duplicates and
zero weights are allowed. The conclusion includes existence of an optimizer. -/
namespace Terminals
open Centers SimpleGraph TerminalLaw Finset
noncomputable section
set_option autoImplicit false
universe u v
variable {X : Type} [Fintype X] {I : Type v}

def valCut (pairs : Finset I) (x y : I → X) (w : I → ℝ) (L : X → Bool) :=
  ∑ i ∈ pairs, w i * sep L (x i) (y i)
def Best (pairs : Finset I) (x y : I → X) (w : I → ℝ) (L : X → Bool) :=
  ∀ A : X → Bool, valCut pairs x y w A ≤ valCut pairs x y w L
def cost {V : Type u} (G : SimpleGraph V) (j : X → V) (pairs : Finset I) (x y : I → X) (w : I → ℝ) :=
  ∑ i ∈ pairs, w i * (G.dist (j (x i)) (j (y i)) : ℝ)
def optimum (m : ℕ) (pairs : Finset I) (x y : I → X) (w : I → ℝ) (L : X → Bool) :=
   3 * (∑ i ∈ pairs, w i) + 3*(m:ℝ) * valCut pairs x y w L

omit [Fintype X] in
theorem upper {V : Type u} [Nontrivial V] [Finite V] {G : SimpleGraph V} (conn : G.Connected)
    (j : X → V) (pairs : Finset I) (x y : I → X) (w : I → ℝ)
    (hw : ∀ i ∈ pairs, 0 ≤ w i) {L : X → Bool} (best : Best pairs x y w L)
    {m : ℕ} (size : coverMin G ≤ m+1) :
    cost G j pairs x y w ≤ optimum m pairs x y w L := by
  have H := (simultaneous conn).at_min.pad (k:=3*m) (by omega)
  have cut : ∀ f : V → Bool,
      ∑ i ∈ pairs, w i * sep f ((j ∘ x) i) ((j ∘ y) i) ≤ valCut pairs x y w L :=
    fun f => best (f ∘ j)
  simpa only [cost,optimum,Nat.cast_ofNat,Nat.cast_mul,Function.comp_apply] using
    H.linear pairs (j ∘ x) (j ∘ y) w hw cut

theorem realise (m : ℕ) (pairs : Finset I) (x y : I → X) (w : I → ℝ)
    (hw : ∀ i ∈ pairs, 0 ≤ w i) (hne : ∀ i ∈ pairs, x i ≠ y i)
    {L : X → Bool} (best : Best pairs x y w L) :
    ∃ V : Type, ∃ G : SimpleGraph V, Nontrivial V ∧ Finite V ∧ G.Connected ∧
       coverMin G = m+1 ∧ bipartiteOrder G - G.indepNum = m+1 ∧
       ∃ j : X → V, Function.Injective j ∧ cost G j pairs x y w = optimum m pairs x y w L := by
  let G := Sharp.graph m L
  let J := Sharp.leaf (X:=X) m
  let _ : Nontrivial (Sharp.Node m X) := Sharp.node_nontrivial m X
  have p := Sharp.parameters m L
  refine ⟨Sharp.Node m X,G,inferInstance,inferInstance,Sharp.connected m L,p.1,p.2,
    J,Sharp.leaf_injective m,le_antisymm (upper (Sharp.connected m L) J pairs x y w hw best p.1.le) ?_⟩
  have low (i : I) (hi : i ∈ pairs) :
      3 + 3*(m:ℝ)*sep L (x i) (y i) ≤ (G.dist (J (x i)) (J (y i)):ℝ) := by
    have d := Sharp.distance_lower m L (x i) (y i) (hne i hi)
    unfold sep
    split <;> rename_i h <;> simp only [h, ↓reduceIte] at d <;> exact_mod_cast d
  calc
    optimum m pairs x y w L =
       ∑ i ∈ pairs, w i * (3+3*(m:ℝ)*sep L (x i) (y i)) := by
      unfold optimum valCut
      simp only [Finset.mul_sum,mul_add,Finset.sum_add_distrib]
      congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
    _ ≤ _ := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (low i hi) (hw i hi)

/-- A finite cut actually attains the exact universal optimum simultaneously
    for the two graph classes with prescribed parameters. -/
theorem sharp_weighted (m : ℕ) (pairs : Finset I) (x y : I → X) (w : I → ℝ)
    (hw : ∀ i ∈ pairs, 0 ≤ w i) (hne : ∀ i ∈ pairs, x i ≠ y i) :
    ∃ L : X → Bool, Best pairs x y w L ∧
     (∀ (V : Type) [Nontrivial V] [Finite V] (G : SimpleGraph V),
       G.Connected → (coverMin G ≤ m+1 ∨ bipartiteOrder G - G.indepNum ≤ m+1) →
       ∀ j : X → V, cost G j pairs x y w ≤ optimum m pairs x y w L) ∧
     (∃ V : Type, ∃ G : SimpleGraph V, Nontrivial V ∧ Finite V ∧ G.Connected ∧
       coverMin G = m+1 ∧ bipartiteOrder G - G.indepNum = m+1 ∧
       ∃ j : X → V, Function.Injective j ∧ cost G j pairs x y w = optimum m pairs x y w L) := by
  classical
  obtain ⟨L,_,hL⟩ := Finset.exists_max_image (Finset.univ : Finset (X → Bool))
    (valCut pairs x y w) Finset.univ_nonempty
  have hb : Best pairs x y w L := fun f => hL f (Finset.mem_univ _)
  refine ⟨L,hb,?_,realise m pairs x y w hw hne hb⟩
  intro V _ _ G conn h j
  apply upper conn j pairs x y w hw hb
  exact h.elim id fun e => (Centers.coverMin_le_gap G).trans e

#print axioms upper
#print axioms realise
#print axioms sharp_weighted
end
end Terminals
