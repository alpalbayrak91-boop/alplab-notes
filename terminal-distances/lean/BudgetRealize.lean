import BudgetInflate

/-! Exact simultaneous realization of the cut-count metric. The graph is
built without any restrictions on the number, repetition, or orientation
of the cuts. Distance lower bounds use integer-valued 1-Lipschitz
potentials based at each designated leaf. -/
namespace Terminals.STBudget
open Centers SimpleGraph TerminalLaw Stability
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open scoped Classical

variable {R X : Type}
namespace Inflate
variable (d : R → R → ℕ) (j : X → R) (x : X)

def portRank (i : R) : Port R X → ℕ
  | .inl k => if d (j x) i < d (j x) k then 2 else 1
  | .inr (.inl _) => 1
  | .inr (.inr y) => if y = x then 1 else 2

def level : Node R X → ℕ
  | .inl (i,p) => 3*d (j x) i + portRank d j x i p
  | .inr (.inl (i,k)) => if d (j x) i < d (j x) k then 3*d (j x) i + 3
        else if d (j x) i = d (j x) k then 3*d (j x) i + 1 else 3*d (j x) i
  | .inr (.inr y) => 3*d (j x) (j y) + if y=x then 0 else 3

theorem port_bounds (i : R) (p : Port R X) :
    1 ≤ portRank d j x i p ∧ portRank d j x i p ≤ 2 := by
  rcases p with k | (b|y) <;> simp only [portRank] <;> (try split_ifs) <;> omega

theorem touches_level (geo : Geodesic R d) {q : R × Port R X} {w : Outer R X}
    (h : touches d j q w) :
    level d j x (.inl q) ≤ level d j x (.inr w)+1 ∧
    level d j x (.inr w) ≤ level d j x (.inl q)+1 := by
  rcases q with ⟨i,p⟩
  rcases p with k|(b|z) <;> rcases w with ⟨a,b⟩|y
  · change (i=a ∧ k=b) ∨ (i=b ∧ k=a ∧ d a b = 1) at h
    rcases h with ⟨hi,hk⟩ | ⟨hi,hk,e⟩
    · subst i k
      simp only [level,portRank]
      split_ifs <;> omega
    · subst i k
      have f := geo.lip (j x) a b e
      have g := geo.lip (j x) b a ((geo.symm b a).trans e)
      simp only [level,portRank]
      split_ifs <;> omega
  · exact False.elim h
  · exact False.elim h
  · exact False.elim h
  · exact False.elim h
  · change z=y ∧ i=j z at h
    obtain ⟨hzy,hi⟩ := h
    subst i y
    by_cases hz : z=x <;> simp [level,portRank,hz]; omega

theorem edge_level (geo : Geodesic R d) {u v : Node R X} (h : (graph d j).Adj u v) :
    level d j x v ≤ level d j x u + 1 := by
  rcases u with ⟨i,p⟩ | w <;> rcases v with ⟨k,q⟩ | z
  · have he : i=k := h.1
    subst k
    have hp := port_bounds d j x i p
    have hq := port_bounds d j x i q
    simp only [level]
    omega
  · exact (touches_level d j x geo h).2
  · exact (touches_level d j x geo h).1
  · exact False.elim h

theorem walk_level (geo : Geodesic R d) {u v : Node R X} (p : (graph d j).Walk u v) :
    level d j x v ≤ level d j x u + p.length := by
  induction p with
  | nil => simp
  | cons h q ih =>
    have hh := edge_level d j x geo h
    rw [Walk.length_cons]
    omega

theorem lower [Nonempty R] (geo : Geodesic R d) (y : X) (hne : x ≠ y) :
    3 + 3*d (j x) (j y) ≤ (graph d j).dist (leaf R x) (leaf R y) := by
  obtain ⟨p,hp⟩ := (connected d j geo).exists_walk_length_eq_dist (leaf R x) (leaf R y)
  have he := walk_level d j x geo p
  rw [hp] at he
  simpa [level,leaf,geo.diag,Ne.symm hne,add_comm] using he

theorem inside (i : R) (p q : Port R X) :
    (graph d j).dist (.inl (i,p)) (.inl (i,q)) ≤ 1 := by
  by_cases h : p = q
  · subst q
    simp
  · exact (dist_eq_one_iff_adj.mpr (show (graph d j).Adj (.inl (i,p)) (.inl (i,q))
      from ⟨rfl, by simp [h]⟩)).le

theorem upper_inside [Nonempty R] (geo : Geodesic R d) (i k : R) (p q : Port R X) :
    (graph d j).dist (.inl (i,p)) (.inl (k,q)) ≤ 3*d i k+1 := by
  generalize hd : d i k = n
  induction n using Nat.strongRecOn generalizing k q with
  | ind n ih =>
    by_cases eq : i=k
    · subst k
      exact (inside d j i p q).trans (by omega)
    obtain ⟨l,h1,h2⟩ := geo.step i k eq
    let a : Node R X := .inl (i,p)
    let b : Node R X := .inl (l,.inl k)
    let c : Node R X := .inr (.inl (l,k))
    let u : Node R X := .inl (k,.inl l)
    let e : Node R X := .inl (k,q)
    let G := graph d j
    have hab : G.dist a b ≤ 3*d i l+1 := ih (d i l) (by omega) l (.inl k) rfl
    have hbc : G.dist b c = 1 := dist_eq_one_iff_adj.mpr (.inl ⟨rfl,rfl⟩)
    have hcu : G.dist c u = 1 := dist_eq_one_iff_adj.mpr (.inr ⟨rfl,rfl,h2⟩)
    have hue : G.dist u e ≤ 1 := inside d j k (.inl l) q
    have hconn : G.Connected := connected d j geo
    have t1 := hconn.dist_triangle (u:=a) (v:=b) (w:=c)
    have t2 := hconn.dist_triangle (u:=a) (v:=c) (w:=u)
    have t3 := hconn.dist_triangle (u:=a) (v:=u) (w:=e)
    change G.dist a e ≤ 3*n+1
    omega

theorem distance_exact [Nonempty R] (geo : Geodesic R d) (y : X) (hne : x ≠ y) :
    (graph d j).dist (leaf R x) (leaf R y) = 3 + 3*d (j x) (j y) := by
  refine le_antisymm ?_ (lower d j x geo y hne)
  let a := leaf R x
  let b : Node R X := .inl (j x,.inr (.inr x))
  let c : Node R X := .inl (j y,.inr (.inr y))
  let e := leaf R y
  let G := graph d j
  have hab : G.dist a b = 1 := dist_eq_one_iff_adj.mpr ⟨rfl,rfl⟩
  have hbc : G.dist b c ≤ 3*d (j x) (j y)+1 :=
    upper_inside d j geo _ _ (.inr (.inr x)) (.inr (.inr y))
  have hce : G.dist c e = 1 := dist_eq_one_iff_adj.mpr ⟨rfl,rfl⟩
  have hconn : G.Connected := connected d j geo
  have t1 := hconn.dist_triangle (u:=a) (v:=b) (w:=c)
  have t2 := hconn.dist_triangle (u:=a) (v:=c) (w:=e)
  change G.dist a e ≤ 3 + 3*d (j x) (j y)
  omega
end Inflate

/-- Simultaneous realization on the requested finset. The injection is
defined on all of X, even if some terminals have no constraints. -/
theorem laminar_realise [Fintype X] (S : Finset X) (L : List (X → Bool)) (lam : laminar S L) :
    ∃ V : Type, ∃ G : SimpleGraph V, Nontrivial V ∧ Finite V ∧ G.Connected ∧
      ∃ j : X → V, Function.Injective j ∧ coverMin G = L.length+1 ∧
      bipartiteOrder G - G.indepNum = L.length+1 ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (G.dist (j x) (j y):ℝ) = 3 + 3*steps L x y := by
  obtain ⟨R,_,_,d,j,tree,card,hd⟩ := metric S L lam
  have hs := Inflate.parameters d j
  refine ⟨Inflate.Node R X, Inflate.graph d j, Inflate.node_nontrivial R X, inferInstance,
    Inflate.connected d j tree.geo, Inflate.leaf R, Inflate.leaf_injective R,
    hs.1.trans card,hs.2.trans card,?_⟩
  intro x hx y hy hne
  rw [Inflate.distance_exact d j x tree.geo y hne]
  simp [hd x hx y hy]

/-- Every compatible cut multiset has a finite connected realization
with both parameters exactly one more than the list length. -/
theorem univ_realise [Fintype X] (L : List (X → Bool)) (lam : laminar Finset.univ L) :
    ∃ V : Type, ∃ G : SimpleGraph V, Nontrivial V ∧ Finite V ∧ G.Connected ∧
      ∃ j : X → V, Function.Injective j ∧ coverMin G = L.length+1 ∧
      bipartiteOrder G - G.indepNum = L.length+1 ∧
      ∀ x y, x ≠ y → (G.dist (j x) (j y):ℝ) = 3 + 3*steps L x y := by
  obtain ⟨V,G,nt,fin,conn,j,inj,hc,hg,hd⟩ := laminar_realise Finset.univ L lam
  exact ⟨V,G,nt,fin,conn,j,inj,hc,hg,fun x y => hd x (Finset.mem_univ _) y (Finset.mem_univ _)⟩

#print axioms Inflate.lower
#print axioms Inflate.upper_inside
#print axioms Inflate.distance_exact
#print axioms laminar_realise
#print axioms univ_realise
end
end Terminals.STBudget
