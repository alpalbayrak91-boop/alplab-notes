import CentersBound
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! The common exceptional case for four and five local degree maxima.
In a cover with independence number at most two, three peaks in the
complement cannot have all pairwise distances at least three. -/

namespace Centers

open SimpleGraph Finset
variable {V : Type*} {G : SimpleGraph V} {u v w : V} {C : Set V}

/-- Points at distance at least three have disjoint open neighborhoods. -/
theorem no_common (hconn : G.Connected) (hd : 3 ≤ G.dist u v) {z : V}
    (hu : G.Adj u z) (hv : G.Adj v z) : False := by
  have ht := hconn.dist_triangle (u:=u) (v:=z) (w:=v)
  rw [dist_eq_one_iff_adj.mpr hu, dist_eq_one_iff_adj.mpr hv.symm] at ht
  omega

variable [Fintype V] [DecidableRel G.Adj]

def IsPeak (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Prop :=
  ∀ x, G.Adj u x → G.degree x ≤ G.degree u

/-- At the start of a shortest walk of length at least two, a peak has
a second neighbor not adjacent to the first step. -/
theorem peak_fork (hconn : G.Connected) (hp : IsPeak G u) (hd : 2 ≤ G.dist u v) :
    ∃ a b, G.Adj u a ∧ G.Adj u b ∧ a ≠ b ∧ ¬G.Adj a b := by
  classical
  obtain ⟨p,hpdist⟩ := hconn.exists_walk_length_eq_dist u v
  let a := p.getVert 1
  let t := p.getVert 2
  have ha : G.Adj u a := by
    simpa [a] using p.adj_getVert_succ (i:=0) (by omega)
  have ht : G.Adj a t := p.adj_getVert_succ (i:=1) (by omega)
  have ht2 : G.dist u t = 2 := by
    have hh := length_eq_dist_of_subwalk hpdist (p.isSubwalk_take 2)
    rw [p.take_length, min_eq_left (by omega)] at hh
    exact hh.symm
  have hut : u ≠ t := fun h => by rw [h, G.dist_self] at ht2; omega
  have hnot : ¬G.Adj u t := fun h => by rw [dist_eq_one_iff_adj.mpr h] at ht2; omega
  by_contra hn
  let A := (G.neighborFinset u).erase a
  have hs : insert u (insert t A) ⊆ G.neighborFinset a := by
    intro x hx
    apply (G.mem_neighborFinset a x).mpr
    rcases mem_insert.mp hx with rfl | hx'
    · exact ha.symm
    rcases mem_insert.mp hx' with rfl | hx''
    · exact ht
    obtain ⟨hne, hx0⟩ := mem_erase.mp hx''
    exact Classical.byContradiction fun h => hn
      ⟨a,x,ha,(G.mem_neighborFinset u x).mp hx0,hne.symm,h⟩
  have htA : t ∉ A := fun h => hnot ((G.mem_neighborFinset u t).mp (mem_erase.mp h).2)
  have huA : u ∉ insert t A := by
    intro h
    have hn' := (mem_insert.mp h).resolve_left hut
    exact G.loopless.irrefl u ((G.mem_neighborFinset u u).mp (mem_erase.mp hn').2)
  have hb : A.card = G.degree u - 1 := by
    unfold A
    rw [card_erase_of_mem ((G.mem_neighborFinset u a).mpr ha), G.card_neighborFinset_eq_degree]
  have hcount := card_le_card hs
  rw [card_insert_of_notMem huA, card_insert_of_notMem htA, hb,
    G.card_neighborFinset_eq_degree] at hcount
  have hlim := hp a ha
  omega

omit [Fintype V] [DecidableRel G.Adj] in
/-- A pair of independent vertices in a cover of independence number
at most two dominates the entire cover. -/
theorem pair_dominates (hconn : G.Connected)
    (hcap : ∀ T : Finset V, (↑T : Set V) ⊆ C → G.IsIndepSet T → T.card ≤ 2)
    {a b z : V} (ha : a ∈ C) (hb : b ∈ C) (hne : a ≠ b) (hn : ¬G.Adj a b)
    (hz : z ∈ C) (hza : z ≠ a) (hzb : z ≠ b) :
    G.Adj a z ∨ G.Adj b z := by
  classical
  let J : Finset V := {a,b}
  have hf : G.IsIndepSet J := by
    intro x hx y hy hxy hadj
    simp only [J, mem_coe, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact hxy rfl
    · exact hn hadj
    · exact hn hadj.symm
    · exact hxy rfl
  by_contra hboth
  have hfar : ∀ t ∈ J, 1 < G.dist t z := by
    intro t ht
    simp only [J, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hconn.one_lt_dist_of_ne_of_not_adj hza.symm (fun h => hboth (Or.inl h))
    · exact hconn.one_lt_dist_of_ne_of_not_adj hzb.symm (fun h => hboth (Or.inr h))
  have hsub : (↑(insert z J) : Set V) ⊆ C := by
    intro t ht
    simp only [J, mem_coe, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact hz
    · exact ha
    · exact hb
  have h := hcap _ hsub (insert_free hf hfar)
  rw [card_insert_of_notMem (by simp [J,hza,hzb] : z ∉ J), show J.card = 2 by simp [J,hne]] at h
  omega

/-- Count the disjoint neighborhoods of the two remaining peaks inside
the union of the neighborhoods of the fork. The original peak contributes
one further vertex to that union. -/
theorem obstruction_at_least (hconn : G.Connected) (hc : G.IsVertexCover C)
    (hcap : ∀ T : Finset V, (↑T : Set V) ⊆ C → G.IsIndepSet T → T.card ≤ 2)
    (hu : u ∉ C) (hv : v ∉ C) (hw : w ∉ C) (hp : IsPeak G u)
    (hvdeg : G.degree u ≤ G.degree v) (hwdeg : G.degree u ≤ G.degree w)
    (huv : 3 ≤ G.dist u v) (huw : 3 ≤ G.dist u w) (hvw : 3 ≤ G.dist v w) : False := by
  classical
  obtain ⟨a,b,ha,hb,hne,hn⟩ := peak_fork hconn hp (show 2 ≤ G.dist u v by omega)
  have hca := (hc ha).resolve_left hu
  have hcb := (hc hb).resolve_left hu
  have hsub (t : V) (ht : t ∉ C) (hd : 3 ≤ G.dist u t) :
      G.neighborFinset t ⊆ G.neighborFinset a ∪ G.neighborFinset b := by
    intro z hz
    have htz := (G.mem_neighborFinset t z).mp hz
    have hcz := (hc htz).resolve_left ht
    have hza : z ≠ a := fun e => no_common hconn hd ha (e ▸ htz)
    have hzb : z ≠ b := fun e => no_common hconn hd hb (e ▸ htz)
    rw [mem_union, G.mem_neighborFinset, G.mem_neighborFinset]
    exact pair_dominates hconn hcap hca hcb hne hn hcz hza hzb
  have hj : insert u (G.neighborFinset v ∪ G.neighborFinset w) ⊆
      G.neighborFinset a ∪ G.neighborFinset b := by
    refine insert_subset_iff.mpr ⟨mem_union.mpr (Or.inl ((G.mem_neighborFinset a u).mpr ha.symm)), ?_⟩
    exact union_subset (hsub v hv huv) (hsub w hw huw)
  have hdis : Disjoint (G.neighborFinset v) (G.neighborFinset w) := by
    refine disjoint_left.mpr ?_
    intro z hz hzw
    exact no_common hconn hvw ((G.mem_neighborFinset v z).mp hz) ((G.mem_neighborFinset w z).mp hzw)
  have hnew : u ∉ G.neighborFinset v ∪ G.neighborFinset w := by
    intro h
    rcases mem_union.mp h with h | h
    · exact hu ((hc ((G.mem_neighborFinset v u).mp h)).resolve_left hv)
    · exact hu ((hc ((G.mem_neighborFinset w u).mp h)).resolve_left hw)
  have hcount := (card_le_card hj).trans (card_union_le _ _)
  rw [card_insert_of_notMem hnew, card_union_of_disjoint hdis] at hcount
  simp only [G.card_neighborFinset_eq_degree] at hcount
  have h1 := hp a ha
  have h2 := hp b hb
  omega

/-- Three peaks outside a cover of independence number at most two
cannot have all three distances at least three. -/
theorem three_peaks_g2 (hconn : G.Connected) (hc : G.IsVertexCover C)
    (hcap : ∀ T : Finset V, (↑T : Set V) ⊆ C → G.IsIndepSet T → T.card ≤ 2)
    (hu : u ∉ C) (hv : v ∉ C) (hw : w ∉ C)
    (pu : IsPeak G u) (pv : IsPeak G v) (pw : IsPeak G w)
    (huv : 3 ≤ G.dist u v) (huw : 3 ≤ G.dist u w) (hvw : 3 ≤ G.dist v w) : False := by
  have hvu : 3 ≤ G.dist v u := by rw [dist_comm]; exact huv
  have hwu : 3 ≤ G.dist w u := by rw [dist_comm]; exact huw
  have hwv : 3 ≤ G.dist w v := by rw [dist_comm]; exact hvw
  by_cases h : G.degree u ≤ G.degree v ∧ G.degree u ≤ G.degree w
  · exact obstruction_at_least hconn hc hcap hu hv hw pu h.1 h.2 huv huw hvw
  by_cases h' : G.degree v ≤ G.degree w
  · exact obstruction_at_least hconn hc hcap hv hu hw pv (by omega) h' hvu hvw huw
  exact obstruction_at_least hconn hc hcap hw hu hv pw (by omega) (by omega) hwu hwv huv

/-- A set of peaks separated by at least three has size at most four
if the cover has independence number at most two. -/
theorem separated_peaks_g2 (hconn : G.Connected) (hc : G.IsVertexCover C)
    (hcap : ∀ T : Finset V, (↑T : Set V) ⊆ C → G.IsIndepSet T → T.card ≤ 2)
    (S : Finset V) (hp : ∀ x ∈ S, IsPeak G x)
    (hd : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 3 ≤ G.dist x y) : S.card ≤ 4 := by
  classical
  have inside : (S.filter (fun x => x ∈ C)).card ≤ 2 := by
    refine hcap _ (fun _ hx => (mem_filter.mp hx).2) ?_
    intro x hx y hy hxy hadj
    have d := hd x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hxy
    rw [dist_eq_one_iff_adj.mpr hadj] at d
    omega
  have outside : (S.filter (fun x => x ∉ C)).card ≤ 2 := by
    by_contra hn
    obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := two_lt_card_iff.mp (lt_of_not_ge hn)
    obtain ⟨xs,xc⟩ := mem_filter.mp hx
    obtain ⟨ys,yc⟩ := mem_filter.mp hy
    obtain ⟨zs,zc⟩ := mem_filter.mp hz
    exact three_peaks_g2 hconn hc hcap xc yc zc (hp x xs) (hp y ys) (hp z zs)
      (hd x xs y ys hxy) (hd x xs z zs hxz) (hd y ys z zs hyz)
  have he := card_filter_add_card_filter_not (s:=S) (fun x => x ∈ C)
  omega

#print axioms peak_fork
#print axioms three_peaks_g2
#print axioms separated_peaks_g2
end Centers
