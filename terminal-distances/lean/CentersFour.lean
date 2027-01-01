import CentersPack

/-! Local packing and metric reductions for four peaks. -/
namespace Centers.Four
open SimpleGraph Finset
variable {V : Type*} {G : SimpleGraph V} {C : Set V} {g : ℕ} {u v w z : V}

def Pack (G : SimpleGraph V) (C : Set V) (S : Finset V) : Prop :=
  (↑S : Set V) ⊆ C ∧ G.IsIndepSet S

def Capacity (G : SimpleGraph V) (C : Set V) (g : ℕ) : Prop :=
  ∀ T : Finset V, (↑T : Set V) ⊆ C → G.IsIndepSet T → T.card ≤ g

theorem Pack.join [DecidableEq V] {S T : Finset V} (hs : Pack G C S) (ht : Pack G C T)
    (h : ∀ x ∈ S, ∀ y ∈ T, 1 < G.dist x y) :
    Pack G C (S ∪ T) ∧ (S ∪ T).card = S.card + T.card := by
  refine ⟨⟨?_,?_⟩,card_union_of_disjoint (disjoint_left.mpr ?_)⟩
  · intro x hx
    exact (mem_union.mp hx).elim (fun ha => hs.1 ha) (fun hb => ht.1 hb)
  · intro x hx y hy hxy hadj
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hs.2 hx hy hxy hadj
    · exact (h x hx y hy).ne (dist_eq_one_iff_adj.mpr hadj).symm
    · exact (h y hy x hx).ne (dist_eq_one_iff_adj.mpr hadj.symm).symm
    · exact ht.2 hx hy hxy hadj
  · intro x hx ht'
    simpa using h x hx x ht'

theorem Pack.add_point [DecidableEq V] {S : Finset V} (hs : Pack G C S)
    (hu : u ∈ C) (h : ∀ x ∈ S, 1 < G.dist x u) :
    Pack G C (insert u S) ∧ (insert u S).card = S.card+1 := by
  refine ⟨⟨?_, insert_free hs.2 h⟩,card_insert_of_notMem (fun hz => by simpa using h u hz)⟩
  intro x hx
  rcases mem_insert.mp hx with rfl | hh
  · exact hu
  exact hs.1 hh

theorem Pack.touch {S : Finset V} (hs : Pack G C S) (cap : Capacity G C g)
    (hsize : g ≤ S.card) (hu : u ∈ C) : ∃ x ∈ S, G.dist x u ≤ 1 := by
  classical
  by_contra hn
  obtain ⟨h0,h1⟩ := hs.add_point hu (fun x hx => lt_of_not_ge (fun h => hn ⟨x,hx,h⟩))
  have hh := cap _ h0.1 h0.2
  omega

theorem path_position (p : G.Walk u v) (hp : p.length = G.dist u v) {i : ℕ}
    (hi : i ≤ p.length) :
    G.dist u (p.getVert i) = i ∧ G.dist (p.getVert i) v = p.length-i := by
  constructor
  · rw [← length_eq_dist_of_subwalk hp (p.isSubwalk_take i),p.take_length,min_eq_left hi]
  · rw [← length_eq_dist_of_subwalk hp (p.isSubwalk_drop i),p.drop_length]

/-- Points with zero triangle excess between the two endpoints. -/
def OnLine (G : SimpleGraph V) (u v z : V) : Prop :=
  G.dist u z + G.dist z v = G.dist u v

/-- Select covered endpoints of a sequence of disjoint path edges, retaining
the positions along the chosen shortest walk. -/
theorem strip (hc : G.IsVertexCover C) (p : G.Walk u v)
    (hp : p.length = G.dist u v) (start n : ℕ)
    (hlen : ∀ i < n, start + 3*i < p.length) :
    ∃ T : Finset V, T.card = n ∧ Pack G C T ∧
      ∀ z ∈ T, ∃ i, start ≤ i ∧ i ≤ p.length ∧ z = p.getVert i := by
  classical
  have hex (i : Fin n) : ∃ t, start+3*i.val ≤ t ∧ t ≤ start+3*i.val+1 ∧ p.getVert t ∈ C := by
    rcases hc (p.adj_getVert_succ (hlen i.val i.isLt)) with h | h
    · exact ⟨_,by omega,by omega,h⟩
    · exact ⟨_,by omega,by omega,h⟩
  let k (i : Fin n) := (hex i).choose
  let f (i : Fin n) := p.getVert (k i)
  have hk (i : Fin n) : start+3*i.val ≤ k i ∧ k i ≤ start+3*i.val+1 ∧
      f i ∈ C ∧ k i ≤ p.length ∧ G.dist u (f i) = k i := by
    obtain ⟨hl,hr,ht⟩ := (hex i).choose_spec
    change start+3*i.val ≤ k i at hl
    change k i ≤ start+3*i.val+1 at hr
    have hh := hlen i.val i.isLt
    have hb : k i ≤ p.length := by omega
    exact ⟨hl,hr,ht,hb,(path_position p hp hb).1⟩
  have inj : Function.Injective f := by
    intro i j e
    have hi := hk i
    have hj := hk j
    rw [e] at hi
    apply Fin.ext
    omega
  refine ⟨univ.image f,?_,⟨?_,?_⟩,?_⟩
  · rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin]
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (hk i).2.2.1
  · intro x hx y hy hne ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    have hi := hk i
    have hj := hk j
    have h := ha.diff_dist_adj (u:=u)
    exact hne (congrArg f (Fin.ext (by omega)))
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    have hi := hk i
    exact ⟨k i,by omega,by omega,rfl⟩

theorem apart (conn : G.Connected) {i j : ℕ}
    (hd : i+j ≤ G.dist u v) (hx : G.dist u w < i) (hy : G.dist v z < j) :
    1 < G.dist w z := by
  have h1 := conn.dist_triangle (u:=u) (v:=w) (w:=v)
  have h2 := conn.dist_triangle (u:=w) (v:=z) (w:=v)
  rw [G.dist_comm (u:=z) (v:=v)] at h2
  omega

variable [Fintype V] [DecidableRel G.Adj]

/-- If two opposite peaks are separated from a geodesic by more than
k, two radius-k open balls can be packed together with the path. -/
theorem small_deficit (conn : G.Connected) (hc : G.IsVertexCover C) (cap : Capacity G C g)
    (pw : IsPeak G w) (pz : IsPeak G z)
    (k : ℕ) (hk : k + G.dist u v + 2 = 3*g)
    (hsep : k+k ≤ G.dist w z)
    (hw : G.dist u w + G.dist w v = G.dist u v + 2*k+1)
    (hz : G.dist u z + G.dist z v = G.dist u v + 2*k+1) : k ≤ 1 := by
  classical
  by_contra hn
  obtain ⟨p,hp⟩ := conn.exists_walk_length_eq_dist u v
  obtain ⟨T,ht,htp,htz⟩ := strip hc p hp 0 ((G.dist u v+2)/3) (by intro i hi; omega)
  obtain ⟨A,ha,hai,haB,haN⟩ := open_peak hc conn pw k (by omega)
    (show k ≤ G.dist w z by omega)
  obtain ⟨B,hb,hbi,hbB,hbN⟩ := open_peak hc conn pz k (by omega)
    (show k ≤ G.dist z w by rw [dist_comm]; omega)
  have hA : Pack G C A := ⟨ha,hai⟩
  have hB : Pack G C B := ⟨hb,hbi⟩
  obtain ⟨hab,hsize⟩ := hA.join hB (fun x hx y hy => apart conn hsep (haB x hx) (hbB y hy))
  have sep (t : V) (he : G.dist u t + G.dist t v = G.dist u v + 2*k+1)
      (x : V) (hx : x ∈ T) (y : V) (hy : G.dist t y < k) : 1 < G.dist x y := by
    obtain ⟨i,_,hi,rfl⟩ := htz x hx
    obtain ⟨hl,hr⟩ := path_position p hp hi
    have h1 := conn.dist_triangle (u:=u) (v:=p.getVert i) (w:=t)
    have h2 := conn.dist_triangle (u:=t) (v:=p.getVert i) (w:=v)
    rw [G.dist_comm (u:=p.getVert i) (v:=t)] at h1
    have h3 := conn.dist_triangle (u:=t) (v:=y) (w:=p.getVert i)
    rw [G.dist_comm (u:=y) (v:=p.getVert i)] at h3
    omega
  have sep' (x : V) (hx : x ∈ T) (y : V) (hy : y ∈ A ∪ B) : 1 < G.dist x y := by
    rcases mem_union.mp hy with h | h
    · exact sep w hw x hx y (haB y h)
    · exact sep z hz x hx y (hbB y h)
  obtain ⟨hpack,hcount⟩ := htp.join hab sep'
  have hf := cap _ hpack.1 hpack.2
  omega

/-- A fork at the first endpoint and an open ball at the other
endpoint force a sufficiently distant peak into the cover. -/
theorem forced_cover (conn : G.Connected) (hc : G.IsVertexCover C) (cap : Capacity G C g)
    (pu : IsPeak G u) (pv : IsPeak G v) (hd : 3*g ≤ G.dist u v+3)
    (hh : 4 ≤ G.dist u v ∨ (3 ≤ G.dist u v ∧ v ∈ C)) : u ∈ C := by
  classical
  by_contra hu
  obtain ⟨a,b,ha,hb,hne,hn⟩ := peak_fork conn pu (show 2 ≤ G.dist u v by omega)
  let T : Finset V := {a,b}
  have ht : Pack G C T := by
    refine ⟨?_,?_⟩
    · intro z hz
      simp only [T,mem_coe,mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (hc ha).resolve_left hu
      exact (hc hb).resolve_left hu
    intro x hx y hy hxy hadj
    simp only [T,mem_coe,mem_insert,mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact hxy rfl
    · exact hn hadj
    · exact hn hadj.symm
    · exact hxy rfl
  have ht2 : T.card = 2 := by simp [T,hne]
  have hnear (z : V) (hz : z ∈ T) : G.dist u z < 2 := by
    simp only [T,mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl
    · rw [dist_eq_one_iff_adj.mpr ha]; decide
    rw [dist_eq_one_iff_adj.mpr hb]; decide
  rcases hh with hh | ⟨hh,hv⟩
  · obtain ⟨B,hbc,hbi,hball,hsize⟩ := open_peak hc conn pv (G.dist u v-2)
      (by omega) (show G.dist u v-2 ≤ G.dist v u by rw [dist_comm]; omega)
    have hB : Pack G C B := ⟨hbc,hbi⟩
    obtain ⟨hp,hq⟩ := ht.join hB (fun x hx y hy =>
      apart conn (by omega) (hnear x hx) (hball y hy))
    have := cap _ hp.1 hp.2
    omega
  have hh' : 3 ≤ G.dist u v := hh
  by_cases dl : 4 ≤ G.dist u v
  · obtain ⟨B,hbc,hbi,hball,hsize⟩ := open_peak hc conn pv (G.dist u v-2)
      (by omega) (show G.dist u v-2 ≤ G.dist v u by rw [dist_comm]; omega)
    have hB : Pack G C B := ⟨hbc,hbi⟩
    obtain ⟨hp,hq⟩ := ht.join hB (fun x hx y hy =>
      apart conn (by omega) (hnear x hx) (hball y hy))
    have := cap _ hp.1 hp.2
    omega
  obtain ⟨hp,hq⟩ := ht.add_point hv (fun x hx => by
    have := hnear x hx
    have := conn.dist_triangle (u:=u) (v:=x) (w:=v)
    omega)
  have := cap _ hp.1 hp.2
  omega

/-- At g = 2 an equilateral triple at distance three is impossible. -/
theorem no_three (conn : G.Connected) (hc : G.IsVertexCover C) (cap : Capacity G C 2)
    (pu : IsPeak G u) (pv : IsPeak G v) (pw : IsPeak G w)
    (uv : 3 ≤ G.dist u v) (uw : 3 ≤ G.dist u w) (vw : 3 ≤ G.dist v w) : False := by
  classical
  have vu : 3 ≤ G.dist v u := by rw [dist_comm]; exact uv
  have wu : 3 ≤ G.dist w u := by rw [dist_comm]; exact uw
  by_cases hu : u ∈ C
  · have hv := forced_cover conn hc cap pv pu (by omega) (.inr ⟨vu,hu⟩)
    have hw := forced_cover conn hc cap pw pu (by omega) (.inr ⟨wu,hu⟩)
    have hu' : Pack G C {u} := by
      refine ⟨by simpa using hu,?_⟩
      intro x hx y hy hxy
      exact False.elim (hxy ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm))
    obtain ⟨h1,h2⟩ := hu'.add_point hv (by simp; omega)
    obtain ⟨h3,h4⟩ := h1.add_point hw (by simp; omega)
    have := cap _ h3.1 h3.2
    rw [card_singleton] at h2
    omega
  have hv : v ∉ C := fun h => hu (forced_cover conn hc cap pu pv (by omega) (.inr ⟨uv,h⟩))
  have hw : w ∉ C := fun h => hu (forced_cover conn hc cap pu pw (by omega) (.inr ⟨uw,h⟩))
  exact three_peaks_g2 conn hc cap hu hv hw pu pv pw uv uw vw

omit [Fintype V] [DecidableRel G.Adj] in
theorem subdistance (p : G.Walk u v) {i j : ℕ} (hij : i ≤ j) :
    G.dist (p.getVert i) (p.getVert j) ≤ j-i := by
  have hh := G.dist_le ((p.take j).drop i)
  rw [Walk.drop_length,p.take_length,p.take_getVert,min_eq_right hij] at hh
  omega

#print axioms small_deficit
#print axioms forced_cover
#print axioms no_three
end Centers.Four
