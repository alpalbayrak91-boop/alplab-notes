import Mathlib.Combinatorics.SimpleGraph.VertexCover
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! Independent centers in a vertex cover.

All distances in this file are measured in the original simple graph.
A cut condition expresses connectivity on the centers at distance at most
three. Maximality inside the cover alone would not ensure this condition.
-/

namespace Centers

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {C : Set V} {J : Finset V}

/-- Every nontrivial cut of the centers has an edge of length at most three. -/
def Linked (G : SimpleGraph V) (J : Finset V) : Prop :=
  ∀ A : Finset V, A ⊆ J → A.Nonempty → A ≠ J →
    ∃ x ∈ A, ∃ y ∈ J, y ∉ A ∧ G.dist x y ≤ 3

/-- Adding a center at distance at most three from an old center preserves the cut condition. -/
theorem Linked.insert [DecidableEq V] (hl : Linked G J) {z : V}
    (hne : ∃ w ∈ J, G.dist w z ≤ 3) : Linked G (insert z J) := by
  obtain ⟨w, hw, hd⟩ := hne
  intro A hA hnon hproper
  by_cases hall : A ∩ J = J
  · have hsub : J ⊆ A := by
      intro u hu
      have hh : u ∈ A ∩ J := by rw [hall]; exact hu
      exact (Finset.mem_inter.mp hh).1
    have hz : z ∉ A := by
      intro hz
      exact hproper (Finset.Subset.antisymm hA (Finset.insert_subset_iff.mpr ⟨hz, hsub⟩))
    exact ⟨w, hsub hw, z, Finset.mem_insert_self _ _, hz, hd⟩
  by_cases hpart : (A ∩ J).Nonempty
  · obtain ⟨u, hu, v, hv, hnot, hud⟩ :=
      hl (A ∩ J) Finset.inter_subset_right hpart hall
    exact ⟨u, (Finset.mem_inter.mp hu).1, v, Finset.mem_insert_of_mem hv,
      fun h => hnot (Finset.mem_inter.mpr ⟨h, hv⟩), hud⟩
  obtain ⟨u, hu⟩ := hnon
  have he : u = z := (Finset.mem_insert.mp (hA hu)).resolve_right
    (fun h => hpart ⟨u, Finset.mem_inter.mpr ⟨hu, h⟩⟩)
  subst u
  exact ⟨z, hu, w, Finset.mem_insert_of_mem hw,
    fun h => hpart ⟨w, Finset.mem_inter.mpr ⟨h, hw⟩⟩, (G.dist_comm ▸ hd)⟩

/-- A vertex not dominated by the current centers supplies a new center.
Follow a shortest walk from its nearest center and use the cover at steps
two and three. The new vertex is far enough from *all* old centers. -/
theorem next_center (hc : G.IsVertexCover C) (hconn : G.Connected)
    (hj : J.Nonempty) {v : V} (hv : v ∈ C)
    (hfar : ∀ w ∈ J, 1 < G.dist w v) :
    ∃ z ∈ C, (∀ w ∈ J, 1 < G.dist w z) ∧ (∃ w ∈ J, G.dist w z ≤ 3) := by
  obtain ⟨u, hu, hmin⟩ := J.exists_min_image (fun w => G.dist w v) hj
  have hd := hfar u hu
  by_cases hshort : G.dist u v ≤ 3
  · exact ⟨v, hv, hfar, u, hu, hshort⟩
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  have hstep {i : ℕ} (hi : 2 ≤ i) (hi' : i ≤ 3) (hz : p.getVert i ∈ C) :
      ∃ z ∈ C, (∀ w ∈ J, 1 < G.dist w z) ∧ (∃ w ∈ J, G.dist w z ≤ 3) := by
    refine ⟨p.getVert i, hz, ?_, u, hu, ?_⟩
    · intro w hw
      have hnear : G.dist u v ≤ G.dist w v := hmin w hw
      have ht := hconn.dist_triangle (u := w) (v := p.getVert i) (w := v)
      have hr := G.dist_le (p.drop i)
      rw [p.drop_length] at hr
      omega
    · have ht := G.dist_le (p.take i)
      rw [p.take_length] at ht
      omega
  rcases hc (p.adj_getVert_succ (i := 2) (by omega)) with h | h
  · exact hstep (i := 2) (by decide) (by decide) h
  · exact hstep (i := 3) (by decide) (by decide) h

/-- Every vertex has a neighbor, including when its only available neighbor is in the cover. -/
theorem exists_neighbor [Nontrivial V] (hconn : G.Connected) (v : V) :
    ∃ u, G.Adj v u := by
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v w
  have hd := hconn.pos_dist_of_ne hw.symm
  exact ⟨_, by simpa using p.adj_getVert_succ (i := 0) (by omega)⟩

/-- Domination of the cover to radius one extends to the whole graph to radius two. -/
theorem extend_domination [Nontrivial V] (hc : G.IsVertexCover C) (hconn : G.Connected)
    (hdom : ∀ v ∈ C, ∃ w ∈ J, G.dist v w ≤ 1) (v : V) :
    ∃ w ∈ J, G.dist v w ≤ 2 := by
  by_cases hv : v ∈ C
  · obtain ⟨w, hw, hd⟩ := hdom v hv
    exact ⟨w, hw, by omega⟩
  obtain ⟨u, hu⟩ := exists_neighbor hconn v
  obtain ⟨w, hw, hd⟩ := hdom u ((hc hu).resolve_left hv)
  have ht := hconn.dist_triangle (u := v) (v := u) (w := w)
  rw [dist_eq_one_iff_adj.mpr hu] at ht
  exact ⟨w, hw, by omega⟩

/-- A nonempty partial family of centers with the desired cut property. -/
def Eligible (G : SimpleGraph V) (C : Set V) (J : Finset V) : Prop :=
  J.Nonempty ∧ (↑J : Set V) ⊆ C ∧ G.IsIndepSet J ∧ Linked G J

theorem eligible_singleton {v : V} (hv : v ∈ C) : Eligible G C {v} := by
  refine ⟨Finset.singleton_nonempty _, by simpa using hv, ?_, ?_⟩
  · intro x hx y hy hxy
    exact False.elim (hxy ((Finset.mem_singleton.mp hx).trans
      (Finset.mem_singleton.mp hy).symm))
  · intro A hsub hne hneq
    obtain ⟨x, hx⟩ := hne
    have hxe : x = v := Finset.mem_singleton.mp (hsub hx)
    subst x
    exact False.elim (hneq (Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hx)))

/-- An independent family stays independent after a well-separated insertion. -/
theorem insert_free [DecidableEq V] (hfree : G.IsIndepSet J) {z : V}
    (hfar : ∀ w ∈ J, 1 < G.dist w z) : G.IsIndepSet (↑(insert z J) : Set V) := by
  intro x hx y hy hxy hadj
  rcases Finset.mem_insert.mp hx with hx | hx <;>
    rcases Finset.mem_insert.mp hy with hy | hy
  · exact hxy (hx.trans hy.symm)
  · subst x
    exact (hfar y hy).ne (dist_eq_one_iff_adj.mpr hadj.symm).symm
  · subst y
    exact (hfar x hx).ne (dist_eq_one_iff_adj.mpr hadj).symm
  · exact hfree hx hy hxy hadj

theorem Eligible.insert [DecidableEq V] (he : Eligible G C J) {z : V}
    (hz : z ∈ C) (hfar : ∀ w ∈ J, 1 < G.dist w z) (hnear : ∃ w ∈ J, G.dist w z ≤ 3) :
    Eligible G C (insert z J) := by
  obtain ⟨_, hsub, hfree, hlink⟩ := he
  refine ⟨Finset.insert_nonempty _ _, ?_, insert_free hfree hfar, hlink.insert hnear⟩
  · intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hj
    · exact hz
    · exact hsub hj

/-- A largest family subject to the cut condition dominates the cover. -/
theorem dominate_of_largest (hc : G.IsVertexCover C) (hconn : G.Connected)
    (he : Eligible G C J) (hlarge : ∀ T, Eligible G C T → T.card ≤ J.card) :
    ∀ v ∈ C, ∃ w ∈ J, G.dist v w ≤ 1 := by
  classical
  intro v hv
  by_contra hn
  have hfar : ∀ w ∈ J, 1 < G.dist w v := by
    intro w hw
    rw [G.dist_comm]
    exact lt_of_not_ge (fun h => hn ⟨w, hw, h⟩)
  obtain ⟨z, hz, hnew, hclose⟩ := next_center hc hconn he.1 hv hfar
  have hzj : z ∉ J := by
    intro h
    have hzz := hnew z h
    rw [G.dist_self] at hzz
    omega
  have hsize := hlarge _ (he.insert hz hnew hclose)
  rw [Finset.card_insert_of_notMem hzj] at hsize
  omega

/-- Every cover of a finite connected graph with at least two vertices admits
a nonempty independent family that dominates the cover at radius one and
the entire graph at radius two, with no center cut of distance above three. -/
theorem exists_centers [Finite V] [Nontrivial V]
    (hc : G.IsVertexCover C) (hconn : G.Connected) :
    ∃ J : Finset V, J.Nonempty ∧ (↑J : Set V) ⊆ C ∧ G.IsIndepSet J ∧
      (∀ v ∈ C, ∃ w ∈ J, G.dist v w ≤ 1) ∧
      (∀ v : V, ∃ w ∈ J, G.dist v w ≤ 2) ∧
      (∀ A : Finset V, A ⊆ J → A.Nonempty → A ≠ J →
        ∃ x ∈ A, ∃ y ∈ J, y ∉ A ∧ G.dist x y ≤ 3) := by
  classical
  let _ := Fintype.ofFinite V
  have hex : C.Nonempty := by
    obtain ⟨v⟩ := (inferInstance : Nonempty V)
    obtain ⟨w, hw⟩ := exists_neighbor hconn v
    rcases hc hw with hv | hwc
    · exact ⟨v, hv⟩
    · exact ⟨w, hwc⟩
  obtain ⟨z, hz⟩ := hex
  let sizes := {m : ℕ | ∃ T : Finset V, Eligible G C T ∧ T.card = m}
  have hne : sizes.Nonempty := ⟨_, {z}, eligible_singleton hz, rfl⟩
  have hb : BddAbove sizes := by
    refine ⟨Fintype.card V, ?_⟩
    rintro n ⟨T, _, rfl⟩
    exact T.card_le_univ
  obtain ⟨J, he, hj⟩ := Nat.sSup_mem hne hb
  have hlarge : ∀ T, Eligible G C T → T.card ≤ J.card := by
    intro T ht
    rw [hj]
    exact le_csSup hb ⟨T, ht, rfl⟩
  have hdom := dominate_of_largest hc hconn he hlarge
  exact ⟨J, he.1, he.2.1, he.2.2.1, hdom, extend_domination hc hconn hdom, he.2.2.2⟩

/-- For a maximum independent set of centers in C, the points of C
that see only one given center form a clique. Otherwise deleting that
center and inserting the two points would give a larger independent set. -/
theorem private_clique {a x y : V}
    (hconn : G.Connected) (hJ : (↑J : Set V) ⊆ C) (hfree : G.IsIndepSet J)
    (hmax : ∀ T : Finset V, (↑T : Set V) ⊆ C → G.IsIndepSet T → T.card ≤ J.card)
    (ha : a ∈ J) (hx : x ∈ C) (hy : y ∈ C)
    (hax : G.dist a x ≤ 1) (hay : G.dist a y ≤ 1)
    (hpx : ∀ j ∈ J, G.dist j x ≤ 1 → j = a)
    (hpy : ∀ j ∈ J, G.dist j y ≤ 1 → j = a) : G.dist x y ≤ 1 := by
  classical
  by_contra hn
  have hd : G.dist x y = 2 := by
    have hh := hconn.dist_triangle (u := x) (v := a) (w := y)
    rw [G.dist_comm (u := x) (v := a)] at hh
    omega
  let K := J.erase a
  have hfar {z : V} (hp : ∀ j ∈ J, G.dist j z ≤ 1 → j = a) :
      ∀ j ∈ K, 1 < G.dist j z := by
    intro j hj
    obtain ⟨hne, hjJ⟩ := Finset.mem_erase.mp hj
    exact lt_of_not_ge (fun hd' => hne (hp j hjJ hd'))
  have hK : G.IsIndepSet K := by
    intro u hu v hv
    exact hfree (Finset.mem_erase.mp hu).2 (Finset.mem_erase.mp hv).2
  have hfx : ∀ j ∈ insert y K, 1 < G.dist j x := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · rw [G.dist_comm, hd]
      decide
    · exact hfar hpx j hj'
  have hind := insert_free (insert_free hK (hfar hpy)) hfx
  have hsub : (↑(insert x (insert y K)) : Set V) ⊆ C := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact hx
    rcases Finset.mem_insert.mp hj' with rfl | hj''
    · exact hy
    exact hJ (Finset.mem_erase.mp hj'').2
  have hxn : x ∉ insert y K := fun h => by simpa using hfx x h
  have hyn : y ∉ K := fun h => by simpa using hfar hpy y h
  have hsize := hmax _ hsub hind
  rw [Finset.card_insert_of_notMem hxn, Finset.card_insert_of_notMem hyn,
    show K.card = J.card - 1 from Finset.card_erase_of_mem ha] at hsize
  omega

#print axioms exists_centers
#print axioms private_clique
end Centers
