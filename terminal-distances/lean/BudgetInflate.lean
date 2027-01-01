import BudgetMetric
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-! Inflation of a geodesic row metric to a finite simple graph.
Each ordered pair of rows has its own exterior port vertex. It links the
two rows if their distance is one, and is pendant otherwise. Extra pendants
and parallel length-two links preserve all desired distances. -/
namespace Terminals.STBudget.Inflate
open Centers SimpleGraph
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
abbrev Port (R X : Type) := R ⊕ (Bool ⊕ X)
abbrev Outer (R X : Type) := (R × R) ⊕ X
abbrev Node (R X : Type) := (R × Port R X) ⊕ Outer R X

variable {R X : Type} (d : R → R → ℕ) (j : X → R)

def touches (q : R × Port R X) (w : Outer R X) : Prop :=
  match q.2, w with
  | .inl y, .inl (a,b) => (q.1=a ∧ y=b) ∨ (q.1=b ∧ y=a ∧ d a b = 1)
  | .inr (.inr x), .inr y => x = y ∧ q.1 = j x
  | _, _ => False

def edge (u v : Node R X) : Prop :=
  match u, v with
  | .inl q, .inl r => q.1 = r.1 ∧ q ≠ r
  | .inl q, .inr w => touches d j q w
  | .inr w, .inl q => touches d j q w
  | .inr _, .inr _ => False

def graph : SimpleGraph (Node R X) where
  Adj := edge d j
  symm := by
    constructor
    intro x y h
    cases x <;> cases y
    · exact ⟨h.1.symm, Ne.symm h.2⟩
    · exact h
    · exact h
    · exact h
  loopless := by
    constructor
    intro x h
    cases x
    · exact h.2 rfl
    · exact h

def leaf (R : Type) (x : X) : Node R X := .inr (.inr x)
theorem leaf_injective (R : Type) : Function.Injective (leaf (X:=X) R) :=
  fun _ _ he => Sum.inr.inj (Sum.inr.inj he)

theorem node_nontrivial (R X : Type) [Nonempty R] : Nontrivial (Node R X) :=
  let r := Classical.arbitrary R
  ⟨⟨.inl (r,.inl r), .inr (.inl (r,r)), by simp⟩⟩

theorem connected [Nonempty R] (geo : Geodesic R d) : (graph d j).Connected := by
  let a := Classical.arbitrary R
  let root : Node R X := .inl (a, .inl a)
  have same (i : R) (p q : Port R X) :
      (graph d j).Reachable (.inl (i,p)) (.inl (i,q)) := by
    by_cases h : p = q
    · subst q
      exact .rfl
    · have ha : (graph d j).Adj (.inl (i,p)) (.inl (i,q)) := ⟨rfl, by simp [h]⟩
      exact ha.reachable
  have row (i : R) (p : Port R X) : (graph d j).Reachable root (.inl (i,p)) := by
    generalize h : d a i = n
    induction n using Nat.strongRecOn generalizing i p with
    | ind n ih =>
      by_cases eq : a=i
      · subst i
        exact same a _ _
      obtain ⟨k,dk,ki⟩ := geo.step a i eq
      have l : (graph d j).Adj (.inl (k,.inl i)) (.inr (.inl (k,i))) :=
        .inl ⟨rfl,rfl⟩
      have r : (graph d j).Adj (.inr (.inl (k,i))) (.inl (i,.inl k)) :=
        .inr ⟨rfl,rfl,ki⟩
      exact (((ih (d a k) (by omega) k (.inl i) rfl).trans l.reachable).trans
        r.reachable).trans (same i _ _)
  rw [connected_iff_exists_forall_reachable]
  refine ⟨root, ?_⟩
  rintro (⟨i,p⟩ | (⟨i,k⟩ | x))
  · exact row i p
  · have h : (graph d j).Adj (.inl (i,.inl k)) (.inr (.inl (i,k))) := .inl ⟨rfl,rfl⟩
    exact (row i _).trans h.reachable
  · have h : (graph d j).Adj (.inl (j x,.inr (.inr x))) (.inr (.inr x)) :=
      ⟨rfl,rfl⟩
    exact (row _ _).trans h.reachable

/-- For counting a bipartite induced subgraph, retain only the row
and color for a clique vertex. Retain the identity of an outer vertex. -/
def code (u : Node R X) (c : Fin 2) : (R × Fin 2) ⊕ Outer R X :=
  match u with
  | .inl q => .inl (q.1,c)
  | .inr w => .inr w

theorem code_eq {u v : Node R X} {c e : Fin 2}
    (he : code u c = code v e) : u = v ∨ ((graph d j).Adj u v ∧ c = e) := by
  rcases u with a | b <;> rcases v with f | g
  · have hh : (a.1,c) = (f.1,e) := Sum.inl.inj he
    have hr : a.1 = f.1 := congrArg (fun q : R × Fin 2 => q.1) hh
    have hc : c = e := congrArg Prod.snd hh
    by_cases h : a = f
    · exact Or.inl (congrArg Sum.inl h)
    · exact Or.inr ⟨⟨hr, h⟩, hc⟩
  · simp [code] at he
  · simp [code] at he
  · exact Or.inl (congrArg Sum.inr (Sum.inr.inj he))

theorem order_upper [Fintype R] [Fintype X] :
    bipartiteOrder (graph d j) ≤ (Fintype.card R)*2 + Fintype.card (Outer R X) := by
  classical
  unfold bipartiteOrder
  apply csSup_le
  · refine ⟨0, ∅, ?_, rfl⟩
    exact ⟨Coloring.mk (fun _ => (0 : Fin 2)) (fun {u _} _ =>
      False.elim (Finset.notMem_empty u.val u.property))⟩
  rintro n ⟨S, ⟨c⟩, rfl⟩
  let f (z : S) := code z.val (c z)
  have hinj : Function.Injective f := by
    intro u v he
    rcases code_eq d j he with hh | ⟨ha,hc⟩
    · exact Subtype.ext hh
    · exact False.elim (c.valid ha hc)
  have h := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_coe, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
  exact h

/-- All the outer vertices together with a spare vertex of each clique. -/
def independentCode : (R ⊕ Outer R X) → Node R X
  | .inl i => .inl (i,.inr (.inl false))
  | .inr w => .inr w

theorem indep_lower [Fintype R] [Fintype X] :
    Fintype.card R + Fintype.card (Outer R X) ≤ (graph d j).indepNum := by
  classical
  let f : R ⊕ Outer R X → Node R X := independentCode
  have hinj : Function.Injective f := by
    rintro (i|u) (j|v) <;> simp [f, independentCode]
  let S := Finset.univ.image f
  have hS : (graph d j).IsIndepSet (↑S : Set (Node R X)) := by
    intro x hx y hy hxy hadj
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
    rcases u with i | w <;> rcases v with j | z
    · have h : i = j := hadj.1
      subst j
      exact hxy rfl
    · exact hadj
    · exact hadj
    · exact hadj
  have hs := hS.card_le_indepNum
  unfold S at hs
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_sum] at hs
  exact hs

/-- Each cover contains at least one of the two unused vertices in each clique.
Choosing one per clique gives independent witnesses even for empty X. -/
theorem cover_lower [Fintype R] [Fintype X] :
    Fintype.card R ≤ coverMin (graph d j) := by
  classical
  obtain ⟨C, hc, hmin⟩ := exists_min_cover (graph d j)
  let spare (i : R) (b : Bool) : Node R X := .inl (i,.inr (.inl b))
  have hex (i : R) : ∃ b, spare i b ∈ C := by
    have ha : (graph d j).Adj (spare i false) (spare i true) := ⟨rfl, by simp⟩
    rcases hc ha with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  let f (i : R) := spare i (hex i).choose
  have hinj : Function.Injective f := by
    intro i j h
    have he := Sum.inl.inj h
    exact congrArg (fun q : R × Port R X => q.1) he
  let S := Finset.univ.image f
  have hsub : (↑S : Set (Node R X)) ⊆ C := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (hex i).choose_spec
  have hfree : (graph d j).IsIndepSet S := by
    intro x hx y hy hxy hadj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact hxy (congrArg f hadj.1)
  have h := (card_le_induced hsub hfree).trans hmin.le
  unfold S at h
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ] at h
  exact h

theorem parameters [Fintype R] [Fintype X] :
    coverMin (graph d j) = Fintype.card R ∧
      bipartiteOrder (graph d j) - (graph d j).indepNum = Fintype.card R := by
  have h1 := cover_lower d j
  have h2 := coverMin_le_gap (graph d j)
  have h3 := order_upper d j
  have h4 := indep_lower d j
  omega


#print axioms connected
#print axioms parameters
end
end Terminals.STBudget.Inflate
