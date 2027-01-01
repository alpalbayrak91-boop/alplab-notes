import CentersBound
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-! A connected extremal graph for every prescribed cut of a finite label type.

There are m+1 cliques. Each has two bridge vertices, two unused vertices,
and one possible attachment for each label. A bridge after each clique
joins it to the next one, except that the last bridge is a pendant vertex.
The label vertices are leaves at distinct attachments at the two ends.
Neither a nonempty label type nor a nonconstant cut is required. -/

namespace Centers
namespace Sharp

open SimpleGraph

abbrev Row (m : ℕ) := Fin (m+1)
abbrev Port (X : Type) := Bool ⊕ (Bool ⊕ X)
abbrev Outer (m : ℕ) (X : Type) := Row m ⊕ X
abbrev Node (m : ℕ) (X : Type) := (Row m × Port X) ⊕ Outer m X

variable {X : Type}

def side (m : ℕ) (b : Bool) : Row m := if b then Fin.last m else 0

def touches {m : ℕ} (cut : X → Bool) (q : Row m × Port X) (w : Outer m X) : Prop :=
  match q.2, w with
  | .inl true, .inl j => q.1 = j
  | .inl false, .inl j => q.1.val = j.val + 1
  | .inr (.inr x), .inr y => x = y ∧ q.1 = side m (cut x)
  | _, _ => False

def edge {m : ℕ} (cut : X → Bool) (u v : Node m X) : Prop :=
  match u, v with
  | .inl q, .inl r => q.1 = r.1 ∧ q ≠ r
  | .inl q, .inr w => touches cut q w
  | .inr w, .inl q => touches cut q w
  | .inr _, .inr _ => False

def graph (m : ℕ) (cut : X → Bool) : SimpleGraph (Node m X) where
  Adj := edge cut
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

def leaf (m : ℕ) (x : X) : Node m X := .inr (.inr x)

theorem leaf_injective (m : ℕ) : Function.Injective (leaf (X := X) m) :=
  fun _ _ he => Sum.inr.inj (Sum.inr.inj he)

theorem node_nontrivial (m : ℕ) (X : Type) : Nontrivial (Node m X) :=
  ⟨⟨.inl (0, .inl false), .inr (.inl 0), by simp⟩⟩

theorem connected (m : ℕ) (cut : X → Bool) : (graph m cut).Connected := by
  let root : Node m X := .inl (0, .inl false)
  have same (i : Row m) (p q : Port X) :
      (graph m cut).Reachable (.inl (i,p)) (.inl (i,q)) := by
    by_cases h : p = q
    · subst q
      exact .rfl
    · have ha : (graph m cut).Adj (.inl (i,p)) (.inl (i,q)) := ⟨rfl, by simp [h]⟩
      exact ha.reachable
  have spine (i : Row m) : (graph m cut).Reachable root (.inl (i,.inl false)) := by
    induction i using Fin.induction with
    | zero => exact .rfl
    | succ i ih =>
      have hleft : (graph m cut).Adj (.inl (i.castSucc,.inl true)) (.inr (.inl i.castSucc)) := rfl
      have hright : (graph m cut).Adj (.inr (.inl i.castSucc)) (.inl (i.succ,.inl false)) := rfl
      exact ((ih.trans (same i.castSucc _ _)).trans hleft.reachable).trans hright.reachable
  have row (i : Row m) (p : Port X) : (graph m cut).Reachable root (.inl (i,p)) :=
    (spine i).trans (same i _ p)
  rw [connected_iff_exists_forall_reachable]
  refine ⟨root, ?_⟩
  rintro (⟨i,p⟩ | (i | x))
  · exact row i p
  · have h : (graph m cut).Adj (.inl (i, .inl true)) (.inr (.inl i)) := rfl
    exact (row i _).trans h.reachable
  · have h : (graph m cut).Adj (.inl (side m (cut x),.inr (.inr x))) (.inr (.inr x)) :=
      ⟨rfl, rfl⟩
    exact (row _ _).trans h.reachable

/-- For counting a bipartite induced subgraph, retain only the row
and color for a clique vertex. Retain the identity of an outer vertex. -/
def code {m : ℕ} (u : Node m X) (c : Fin 2) : (Row m × Fin 2) ⊕ Outer m X :=
  match u with
  | .inl q => .inl (q.1,c)
  | .inr w => .inr w

theorem code_eq {m : ℕ} (cut : X → Bool) {u v : Node m X} {c d : Fin 2}
    (he : code u c = code v d) : u = v ∨ ((graph m cut).Adj u v ∧ c = d) := by
  rcases u with a | b <;> rcases v with f | g
  · have hh : (a.1,c) = (f.1,d) := Sum.inl.inj he
    have hr : a.1 = f.1 := congrArg (fun q : Row m × Fin 2 => q.1) hh
    have hc : c = d := congrArg Prod.snd hh
    by_cases h : a = f
    · exact Or.inl (congrArg Sum.inl h)
    · exact Or.inr ⟨⟨hr, h⟩, hc⟩
  · simp [code] at he
  · simp [code] at he
  · exact Or.inl (congrArg Sum.inr (Sum.inr.inj he))

theorem order_upper [Fintype X] (m : ℕ) (cut : X → Bool) :
    bipartiteOrder (graph m cut) ≤ (m+1)*2 + Fintype.card (Outer m X) := by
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
    rcases code_eq cut he with hh | ⟨ha,hc⟩
    · exact Subtype.ext hh
    · exact False.elim (c.valid ha hc)
  have h := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_coe, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at h
  exact h

/-- All the outer vertices together with a spare vertex of each clique. -/
def independentCode {m : ℕ} : (Row m ⊕ Outer m X) → Node m X
  | .inl i => .inl (i,.inr (.inl false))
  | .inr w => .inr w

theorem indep_lower [Fintype X] (m : ℕ) (cut : X → Bool) :
    m+1 + Fintype.card (Outer m X) ≤ (graph m cut).indepNum := by
  classical
  let f : Row m ⊕ Outer m X → Node m X := independentCode
  have hinj : Function.Injective f := by
    rintro (i|u) (j|v) <;> simp [f, independentCode]
  let S := Finset.univ.image f
  have hS : (graph m cut).IsIndepSet (↑S : Set (Node m X)) := by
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
    Fintype.card_sum, Fintype.card_fin] at hs
  exact hs

/-- Each cover contains at least one of the two unused vertices in each clique.
Choosing one per clique gives independent witnesses even for empty X. -/
theorem cover_lower [Fintype X] (m : ℕ) (cut : X → Bool) :
    m+1 ≤ coverMin (graph m cut) := by
  classical
  obtain ⟨C, hc, hmin⟩ := exists_min_cover (graph m cut)
  let spare (i : Row m) (b : Bool) : Node m X := .inl (i,.inr (.inl b))
  have hex (i : Row m) : ∃ b, spare i b ∈ C := by
    have ha : (graph m cut).Adj (spare i false) (spare i true) := ⟨rfl, by simp⟩
    rcases hc ha with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  let f (i : Row m) := spare i (hex i).choose
  have hinj : Function.Injective f := by
    intro i j h
    have he := Sum.inl.inj h
    exact congrArg (fun q : Row m × Port X => q.1) he
  let S := Finset.univ.image f
  have hsub : (↑S : Set (Node m X)) ⊆ C := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (hex i).choose_spec
  have hfree : (graph m cut).IsIndepSet S := by
    intro x hx y hy hxy hadj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact hxy (congrArg f hadj.1)
  have h := (card_le_induced hsub hfree).trans hmin.le
  unfold S at h
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at h
  exact h

theorem parameters [Fintype X] (m : ℕ) (cut : X → Bool) :
    coverMin (graph m cut) = m+1 ∧
      bipartiteOrder (graph m cut) - (graph m cut).indepNum = m+1 := by
  have h1 := cover_lower m cut
  have h2 := coverMin_le_gap (graph m cut)
  have h3 := order_upper m cut
  have h4 := indep_lower m cut
  omega

/-- A potential of slope at most one on every edge. -/
def high (cut : X → Bool) : Port X → Bool
  | .inl b => b
  | .inr (.inl _) => false
  | .inr (.inr x) => cut x

def level {m : ℕ} (cut : X → Bool) : Node m X → ℕ
  | .inl (i,p) => 3*i.val + if high cut p then 2 else 1
  | .inr (.inl i) => 3*i.val + 3
  | .inr (.inr x) => if cut x then 3*(m+1) else 0

theorem touches_level {m : ℕ} (cut : X → Bool) {q : Row m × Port X} {w : Outer m X}
    (h : touches cut q w) :
    level cut (.inl q) ≤ level cut (.inr w) + 1 ∧
    level cut (.inr w) ≤ level cut (.inl q) + 1 := by
  rcases q with ⟨i,p⟩
  rcases p with b | (b|x) <;> rcases w with j | y
  · cases b
    · change i.val = j.val + 1 at h
      simp only [level, high, Bool.false_eq_true, ite_false]
      omega
    · change i = j at h
      subst j
      simp only [level, high, ite_true]
      omega
  · cases b <;> exact False.elim h
  · exact False.elim h
  · exact False.elim h
  · exact False.elim h
  · change x = y ∧ i = side m (cut x) at h
    obtain ⟨rfl, rfl⟩ := h
    cases e : cut x <;> simp [level, high, side, e]
    omega

theorem edge_level {m : ℕ} (cut : X → Bool) {u v : Node m X}
    (h : (graph m cut).Adj u v) : level cut v ≤ level cut u + 1 := by
  rcases u with ⟨i,p⟩ | w <;> rcases v with ⟨j,q⟩ | z
  · have he : i = j := h.1
    subst j
    simp only [level]
    split <;> split <;> omega
  · exact (touches_level cut h).2
  · exact (touches_level cut h).1
  · exact False.elim h

theorem walk_level {m : ℕ} (cut : X → Bool) {u v : Node m X}
    (p : (graph m cut).Walk u v) : level cut v ≤ level cut u + p.length := by
  induction p with
  | nil => simp
  | cons h q ih =>
    have hh := edge_level cut h
    rw [Walk.length_cons]
    omega

theorem dist_level {m : ℕ} (cut : X → Bool) (u v : Node m X) :
    level cut v ≤ level cut u + (graph m cut).dist u v := by
  obtain ⟨p,hp⟩ := (connected m cut).exists_walk_length_eq_dist u v
  exact hp ▸ walk_level cut p

/-- Distinct leaves have distinct neighbors. -/
theorem shared_neighbor {m : ℕ} (cut : X → Bool) {x y : X} {v : Node m X}
    (hx : (graph m cut).Adj (leaf m x) v) (hy : (graph m cut).Adj (leaf m y) v) : x = y := by
  rcases v with ⟨i,(b | (b|z))⟩ | u
  · cases b <;> exact False.elim hx
  · exact False.elim hx
  · exact hx.1.symm.trans hy.1
  · exact False.elim hx

theorem leaf_separation (m : ℕ) (cut : X → Bool) {x y : X} (hne : x ≠ y) :
    3 ≤ (graph m cut).dist (leaf m x) (leaf m y) := by
  have hconn := connected m cut
  have hgt := hconn.one_lt_dist_of_ne_of_not_adj
    (show leaf m x ≠ leaf m y from fun e => hne (leaf_injective m e))
    (fun h => False.elim h)
  by_contra hn
  obtain ⟨p,hp⟩ := hconn.exists_walk_length_eq_dist (leaf m x) (leaf m y)
  have he : p.length = 2 := by omega
  have h0 := p.adj_getVert_succ (i := 0) (by omega)
  have h1 := p.adj_getVert_succ (i := 1) (by omega)
  rw [p.getVert_zero] at h0
  have hend : p.getVert 2 = leaf m y := by rw [← he, p.getVert_length]
  rw [show 1+1 = 2 by decide, hend] at h1
  exact hne (shared_neighbor cut h0 h1.symm)

theorem distance_lower (m : ℕ) (cut : X → Bool) (x y : X) (hne : x ≠ y) :
    3 + 3*m*(if cut x = cut y then 0 else 1) ≤ (graph m cut).dist (leaf m x) (leaf m y) := by
  have h0 := leaf_separation m cut hne
  have h1 := dist_level cut (leaf m x) (leaf m y)
  have h2 := dist_level cut (leaf m y) (leaf m x)
  rw [SimpleGraph.dist_comm] at h2
  cases hx : cut x <;> cases hy : cut y <;>
    simp [level, leaf, hx, hy] at h0 h1 h2 ⊢ <;> omega

end Sharp

/-- Finite graph realizing the prescribed lower bounds with the desired order constraint. -/
theorem sharp_graph {X : Type} [Fintype X] (m : ℕ) (cut : X → Bool) :
    ∃ V : Type, ∃ G : SimpleGraph V, Nontrivial V ∧ Finite V ∧ G.Connected ∧
      ∃ j : X → V, Function.Injective j ∧
      bipartiteOrder G - G.indepNum ≤ m+1 ∧
      ∀ x y, x ≠ y → 3 + 3*m*(if cut x = cut y then 0 else 1) ≤ G.dist (j x) (j y) :=
  ⟨Sharp.Node m X, Sharp.graph m cut, Sharp.node_nontrivial m X, inferInstance,
    Sharp.connected m cut, Sharp.leaf m, Sharp.leaf_injective m,
    (Sharp.parameters m cut).2.le, Sharp.distance_lower m cut⟩

#print axioms Sharp.connected
#print axioms Sharp.parameters
#print axioms Sharp.distance_lower
#print axioms sharp_graph
end Centers
