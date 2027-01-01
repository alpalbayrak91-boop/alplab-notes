import CentersSharp

/-! Exact pairwise distances for the extremal graph. The matching upper
bound follows by walking across the cliques and does not require the
general random-cut theorem. -/

namespace Centers
namespace Sharp

open SimpleGraph

variable {X : Type}

/-- Within any clique it takes at most one edge to change ports. -/
theorem inside (m : ℕ) (cut : X → Bool) (i : Row m) (p q : Port X) :
    (graph m cut).dist (.inl (i,p)) (.inl (i,q)) ≤ 1 := by
  by_cases h : p = q
  · subst q
    simp
  · exact (dist_eq_one_iff_adj.mpr (show (graph m cut).Adj (.inl (i,p)) (.inl (i,q))
      from ⟨rfl, by simp [h]⟩)).le

/-- Each successive clique costs at most three more edges. -/
theorem from_first (m : ℕ) (cut : X → Bool) (i : Row m) (p q : Port X) :
    (graph m cut).dist (.inl (0,p)) (.inl (i,q)) ≤ 3*i.val+1 := by
  induction i using Fin.induction generalizing q with
  | zero => exact inside m cut 0 p q
  | succ i ih =>
    let a : Node m X := .inl (0,p)
    let b : Node m X := .inl (i.castSucc,.inl true)
    let c : Node m X := .inr (.inl i.castSucc)
    let d : Node m X := .inl (i.succ,.inl false)
    let e : Node m X := .inl (i.succ,q)
    let G := graph m cut
    have hab : G.dist a b ≤ 3*i.val+1 := ih (.inl true)
    have hbc : G.dist b c = 1 := dist_eq_one_iff_adj.mpr (by rfl)
    have hcd : G.dist c d = 1 := dist_eq_one_iff_adj.mpr (by rfl)
    have hde : G.dist d e ≤ 1 := inside m cut i.succ (.inl false) q
    have hconn : G.Connected := connected m cut
    have h1 := hconn.dist_triangle (u:=a) (v:=b) (w:=c)
    have h2 := hconn.dist_triangle (u:=a) (v:=c) (w:=d)
    have h3 := hconn.dist_triangle (u:=a) (v:=d) (w:=e)
    change G.dist a e ≤ 3*(i.val+1)+1
    omega

theorem ends (m : ℕ) (cut : X → Bool) (x y : Bool) (p q : Port X) :
    (graph m cut).dist (.inl (side m x,p)) (.inl (side m y,q)) ≤
      1 + 3*m*(if x = y then 0 else 1) := by
  by_cases h : x = y
  · subst y
    simpa using inside m cut (side m x) p q
  rw [ite_eq_right h, mul_one, add_comm 1]
  cases x <;> cases y
  · exact False.elim (h rfl)
  · exact from_first m cut (Fin.last m) p q
  · rw [dist_comm]
    exact from_first m cut (Fin.last m) q p
  · exact False.elim (h rfl)

theorem distance_exact (m : ℕ) (cut : X → Bool) (x y : X) (hne : x ≠ y) :
    (graph m cut).dist (leaf m x) (leaf m y) =
      3 + 3*m*(if cut x = cut y then 0 else 1) := by
  refine le_antisymm ?_ (distance_lower m cut x y hne)
  let nx : Node m X := .inl (side m (cut x),.inr (.inr x))
  let ny : Node m X := .inl (side m (cut y),.inr (.inr y))
  have hx : (graph m cut).dist (leaf m x) nx = 1 := dist_eq_one_iff_adj.mpr ⟨rfl,rfl⟩
  have hy : (graph m cut).dist ny (leaf m y) = 1 := dist_eq_one_iff_adj.mpr ⟨rfl,rfl⟩
  have hc : (graph m cut).dist nx ny ≤ 1 + 3*m*(if cut x = cut y then 0 else 1) :=
    ends m cut (cut x) (cut y) (.inr (.inr x)) (.inr (.inr y))
  have ht := (connected m cut).dist_triangle (u:=leaf m x) (v:=nx) (w:=ny)
  have ht' := (connected m cut).dist_triangle (u:=leaf m x) (v:=ny) (w:=leaf m y)
  omega

end Sharp

/-- Every prescribed cut has an exact finite connected realization.
Both graph parameters have the target value even for a constant cut. -/
theorem sharp_graph_exact {X : Type} [Fintype X] (m : ℕ) (cut : X → Bool) :
    ∃ V : Type, ∃ G : SimpleGraph V, Nontrivial V ∧ Finite V ∧ G.Connected ∧
      ∃ j : X → V, Function.Injective j ∧ coverMin G = m+1 ∧
      bipartiteOrder G - G.indepNum = m+1 ∧
      ∀ x y, x ≠ y → G.dist (j x) (j y) = 3 + 3*m*(if cut x = cut y then 0 else 1) :=
  ⟨Sharp.Node m X, Sharp.graph m cut, Sharp.node_nontrivial m X, inferInstance,
    Sharp.connected m cut, Sharp.leaf m, Sharp.leaf_injective m,
    (Sharp.parameters m cut).1, (Sharp.parameters m cut).2, Sharp.distance_exact m cut⟩

#print axioms Sharp.distance_exact
#print axioms sharp_graph_exact
end Centers
