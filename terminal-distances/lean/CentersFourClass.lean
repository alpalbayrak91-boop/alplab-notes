import CentersFour

namespace Centers.Four
open SimpleGraph Finset
variable {V : Type*} {G : SimpleGraph V} {C : Set V} {g : ℕ} {u v w z : V}

theorem attach (cap : Capacity G C g)
    (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hc : G.IsVertexCover C) (hu : u ∈ C) (hd : 3*g ≤ G.dist u v+3)
    (hw : w ∈ C) : ∃ i ≤ p.length, G.dist (p.getVert i) w ≤ 1 := by
  classical
  obtain ⟨S,hs,hS,hpos⟩ := strip hc p hp 2 (g-1) (by intro i hi; omega)
  have hfar (x : V) (hx : x ∈ S) : 1 < G.dist x u := by
    obtain ⟨i,hi,hi',rfl⟩ := hpos x hx
    rw [G.dist_comm,(path_position p hp hi').1]
    omega
  obtain ⟨ht,hsize⟩ := hS.add_point hu hfar
  obtain ⟨x,hx,hnear⟩ := ht.touch cap (by omega) hw
  rcases mem_insert.mp hx with rfl | hx'
  · exact ⟨0,Nat.zero_le _,by rw [p.getVert_zero]; exact hnear⟩
  obtain ⟨i,_,hi,rfl⟩ := hpos x hx'
  exact ⟨i,hi,hnear⟩

theorem short_attachment (conn : G.Connected) (p : G.Walk u v)
    (hp : p.length = G.dist u v) {i : ℕ} (hi : i ≤ p.length)
    (hw : G.dist (p.getVert i) w ≤ 1) :
    G.dist u w ≤ i+1 ∧ G.dist w v ≤ p.length-i+1 := by
  have h1 := conn.dist_triangle (u:=u) (v:=p.getVert i) (w:=w)
  have h2 := conn.dist_triangle (u:=w) (v:=p.getVert i) (w:=v)
  rw [G.dist_comm (u:=w) (v:=p.getVert i)] at h2
  obtain ⟨ha,hb⟩ := path_position p hp hi
  omega

theorem not_two (conn : G.Connected) (cap : Capacity G C g) (hc : G.IsVertexCover C)
    (hu : u ∈ C) (hw : w ∈ C) (hd : G.dist u v + 2 = 3*g)
    (huw : G.dist u w = 2) (hwv : G.dist w v+1 = G.dist u v) : False := by
  classical
  obtain ⟨p,hp⟩ := conn.exists_walk_length_eq_dist v u
  rw [G.dist_comm (u:=v) (v:=u)] at hp
  obtain ⟨T,ht,htc,hti,hb⟩ :=
    path_strip hc p (by rw [G.dist_comm]; exact hp) 0 (g-1) (by intro i hi; omega)
  have hT : Pack G C T := ⟨htc,hti⟩
  have hfar (x : V) (hx : x ∈ T) : 1 < G.dist x u ∧ 1 < G.dist x w := by
    have hh := hb x hx
    have h1 := conn.dist_triangle (u:=v) (v:=x) (w:=u)
    have h2 := conn.dist_triangle (u:=v) (v:=x) (w:=w)
    rw [G.dist_comm (u:=v) (v:=u)] at h1
    rw [G.dist_comm (u:=v) (v:=w)] at h2
    omega
  obtain ⟨h0,h1⟩ := hT.add_point hu (fun x hx => (hfar x hx).1)
  have hw' (x : V) (hx : x ∈ insert u T) : 1 < G.dist x w := by
    rcases mem_insert.mp hx with rfl | h
    · omega
    exact (hfar x h).2
  obtain ⟨h2,h3⟩ := h0.add_point hw hw'
  have := cap _ h2.1 h2.2
  omega

variable [Fintype V] [DecidableRel G.Adj]

/-- A tight four-point metric, sorted by opposite distances,
must have one unit pair and two diameter pairs in each row. -/
theorem classify_sorted (conn : G.Connected) (hc : G.IsVertexCover C) (cap : Capacity G C g)
    (hg : 2 ≤ g) (pu : IsPeak G u) (pv : IsPeak G v) (pw : IsPeak G w) (pz : IsPeak G z)
    {a b D : ℕ} (uv : G.dist u v = D) (wz : G.dist w z = D)
    (uw : G.dist u w = a) (zv : G.dist z v = a)
    (uz : G.dist u z = b) (wv : G.dist w v = b)
    (ha : 1 ≤ a) (hab : a ≤ b) (hbD : b ≤ D)
    (ht : a+b+D+3=6*g) (hD : D+2 ≤ 3*g) :
    a = 1 ∧ b = 3*g-2 ∧ D = 3*g-2 := by
  let k := 3*g-2-D
  have hk : k+D+2=3*g := by unfold k; omega
  have hkg := small_deficit conn hc cap pw pz k
    (show k + G.dist u v + 2 = 3*g by omega) (by omega) (by omega) (by omega)
  have hvw : G.dist v w = b := by rw [dist_comm]; exact wv
  have hbig : 4 ≤ D := by
    by_contra hn
    have h2 : g = 2 := by omega
    subst g
    exact no_three conn hc cap pu pv pw (by omega) (by omega) (by omega)
  have vu : G.dist v u = D := by rw [dist_comm]; exact uv
  have zw : G.dist z w = D := by rw [dist_comm]; exact wz
  have cu := forced_cover conn hc cap pu pv (by omega) (.inl (by omega))
  have cw := forced_cover conn hc cap pw pz (by omega) (.inl (by omega))
  have cz := forced_cover conn hc cap pz pw (by omega) (.inl (by omega))
  obtain ⟨p,hp⟩ := conn.exists_walk_length_eq_dist u v
  obtain ⟨i,hi,hiw⟩ := attach cap p hp hc cu (by omega) cw
  obtain ⟨j,hj,hjz⟩ := attach cap p hp hc cu (by omega) cz
  obtain ⟨h1,h2⟩ := short_attachment conn p hp hi hiw
  obtain ⟨h3,h4⟩ := short_attachment conn p hp hj hjz
  have hdist : G.dist (p.getVert i) (p.getVert j) ≤ (j-i)+(i-j) := by
    rcases le_total i j with hij | hji
    · have h := subdistance p hij
      omega
    rw [dist_comm]
    have h := subdistance p hji
    omega
  have h5 := conn.dist_triangle (u:=w) (v:=p.getVert i) (w:=z)
  have h6 := conn.dist_triangle (u:=p.getVert i) (v:=p.getVert j) (w:=z)
  rw [G.dist_comm (u:=w) (v:=p.getVert i)] at h5
  have ha2 : a ≠ 2 := fun _ => not_two conn cap hc cu cw
    (show G.dist u v + 2 = 3*g by omega) (by omega) (by omega)
  omega

#print axioms classify_sorted
end Centers.Four
