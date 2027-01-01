import CentersFourClass

/-! Pairwise distances of degree peaks for an arbitrary fixed vertex cover.
The only size assumption is a bound q on independent subsets of the cover. -/
namespace Centers.Cover
open SimpleGraph Finset Centers.Four

variable {V : Type*} {G : SimpleGraph V} {u v : V} {C : Set V} {q : ℕ}

/-- Two distinct vertices of the cover allow independent witnesses
from both endpoints of a shortest walk. -/
theorem covered_pair (hc : G.IsVertexCover C) (conn : G.Connected)
    (cap : Capacity G C q) (hu : u ∈ C) (hv : v ∈ C) (hne : u ≠ v) :
    G.dist u v + 2 ≤ 3*q := by
  classical
  obtain ⟨p,hp⟩ := conn.exists_walk_length_eq_dist u v
  let s := G.dist u v / 3
  have hh : 3*s ≤ G.dist u v ∧ G.dist u v ≤ 3*s+2 := by unfold s; omega
  obtain ⟨T,ht,htc,hti,hb⟩ := path_strip hc p hp 2 s (by intro i hi; omega)
  have hT : Pack G C T := ⟨htc,hti⟩
  have far (x : V) (hx : x ∈ T) : 1 < G.dist x u := by
    rw [G.dist_comm]
    exact (hb x hx).1
  obtain ⟨h0,h1⟩ := hT.add_point hu far
  have h2 := cap _ h0.1 h0.2
  by_cases hm : G.dist u v ≤ 3*s+1
  · omega
  have h3 (x : V) (hx : x ∈ insert u T) : 1 < G.dist x v := by
    rcases mem_insert.mp hx with rfl | hx'
    · have hpos := conn.pos_dist_of_ne hne
      omega
    have := hb x hx'
    have := conn.dist_triangle (u:=u) (v:=x) (w:=v)
    omega
  obtain ⟨h4,h5⟩ := h0.add_point hv h3
  have := cap _ h4.1 h4.2
  omega

variable [Fintype V] [DecidableRel G.Adj]

/-- At distance at least two, an uncovered peak saves one more unit.
The second endpoint can be any vertex. -/
theorem uncovered_pair (hc : G.IsVertexCover C) (conn : G.Connected)
    (cap : Capacity G C q) (pu : IsPeak G u) (hu : u ∉ C)
    (hd : 2 ≤ G.dist u v) : G.dist u v + 3 ≤ 3*q := by
  classical
  obtain ⟨a,b,ha,hb,hne,hn⟩ := peak_fork conn pu hd
  have hca := (hc ha).resolve_left hu
  have hcb := (hc hb).resolve_left hu
  obtain ⟨p,hp⟩ := conn.exists_walk_length_eq_dist u v
  let s := (G.dist u v-1)/3
  have hh : 3*s ≤ G.dist u v-1 ∧ G.dist u v ≤ 3*s+3 := by unfold s; omega
  obtain ⟨T,ht,htc,hti,hball⟩ := path_strip hc p hp 3 s (by intro i hi; omega)
  have far (z : V) (hz : G.Adj u z) (x : V) (hx : x ∈ T) : 1 < G.dist x z := by
    have h := conn.dist_triangle (u:=u) (v:=z) (w:=x)
    rw [dist_eq_one_iff_adj.mpr hz,G.dist_comm (u:=z) (v:=x)] at h
    have := hball x hx
    omega
  have hT : Pack G C T := ⟨htc,hti⟩
  obtain ⟨h0,h1⟩ := hT.add_point hca (far a ha)
  have h2 (x : V) (hx : x ∈ insert a T) : 1 < G.dist x b := by
    rcases mem_insert.mp hx with rfl | hh'
    · exact conn.one_lt_dist_of_ne_of_not_adj hne hn
    exact far b hb x hh'
  obtain ⟨h3,h4⟩ := h0.add_point hcb h2
  have := cap _ h3.1 h3.2
  omega

/-- Pair inequality and the membership of both endpoints in the
equality case at distance at least two. -/
theorem peak_pair (hc : G.IsVertexCover C) (conn : G.Connected)
    (cap : Capacity G C q) (pu : IsPeak G u) (pv : IsPeak G v) (hne : u ≠ v) :
    G.dist u v + 2 ≤ 3*q ∧
    (2 ≤ G.dist u v → G.dist u v + 2 = 3*q → u ∈ C ∧ v ∈ C) := by
  classical
  by_cases hd : 2 ≤ G.dist u v
  · by_cases hu : u ∈ C
    · by_cases hv : v ∈ C
      · exact ⟨covered_pair hc conn cap hu hv hne,fun _ _ => ⟨hu,hv⟩⟩
      have hh := uncovered_pair hc conn cap pv hv (show 2 ≤ G.dist v u by rw [dist_comm]; exact hd)
      rw [dist_comm] at hh
      omega
    have hh := uncovered_pair hc conn cap pu hu hd
    omega
  have hadj := dist_eq_one_iff_adj.mp (show G.dist u v = 1 by
    have := conn.pos_dist_of_ne hne
    omega)
  have hex : C.Nonempty := (hc hadj).elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)
  obtain ⟨z,hz⟩ := hex
  have he := eligible_singleton (G:=G) hz
  have hh := cap _ he.2.1 he.2.2.1
  rw [card_singleton] at hh
  omega

#print axioms peak_pair
#print axioms uncovered_pair
end Centers.Cover
