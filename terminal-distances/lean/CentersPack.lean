import CentersPeak
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Independent witnesses in separated balls about local degree maxima.
All witnesses lie in the same fixed vertex cover. -/
namespace Centers
open SimpleGraph Finset
variable {V : Type*} {G : SimpleGraph V} {u v : V} {C : Set V}

/-- One covered endpoint of every third edge on a shortest path.
The offset and number of pairs may be arbitrary, including zero pairs. -/
theorem path_strip (hc : G.IsVertexCover C) (p : G.Walk u v)
    (hp : p.length = G.dist u v) (start n : ℕ)
    (hlen : ∀ i < n, start + 3*i < p.length) :
    ∃ T : Finset V, T.card = n ∧ (↑T : Set V) ⊆ C ∧ G.IsIndepSet T ∧
      ∀ z ∈ T, start ≤ G.dist u z ∧ G.dist u z + 2 ≤ start + 3*n := by
  classical
  have pos (i : ℕ) (hi : i ≤ p.length) : G.dist u (p.getVert i) = i := by
    rw [← length_eq_dist_of_subwalk hp (p.isSubwalk_take i), p.take_length, min_eq_left hi]
  have hex (i : Fin n) : ∃ z ∈ C,
      start + 3*i.val ≤ G.dist u z ∧ G.dist u z ≤ start + 3*i.val+1 := by
    have hl := hlen i.val i.isLt
    rcases hc (p.adj_getVert_succ hl) with h | h
    · exact ⟨_,h,by rw [pos _ hl.le]; omega⟩
    · exact ⟨_,h,by rw [pos _ (by omega)]; omega⟩
  let f (i : Fin n) := (hex i).choose
  have hf (i : Fin n) : f i ∈ C ∧ start + 3*i.val ≤ G.dist u (f i) ∧
      G.dist u (f i) ≤ start + 3*i.val+1 := (hex i).choose_spec
  have hinj : Function.Injective f := by
    intro i j he
    have hi := hf i
    have hj := hf j
    rw [he] at hi
    apply Fin.ext
    omega
  refine ⟨univ.image f, ?_, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  · intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact (hf i).1
  · intro x hx y hy hxy hadj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    have hi := hf i
    have hj := hf j
    have hdiff := hadj.diff_dist_adj (u:=u)
    exact hxy (congrArg f (Fin.ext (by omega)))
  · intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    have hi := hf i
    omega

variable [Fintype V] [DecidableRel G.Adj]

/-- Every open ball of radius r ≥ 2 at a peak reaching distance r
contains at least the ceiling of r/3 independent vertices of the cover. -/
theorem open_peak (hc : G.IsVertexCover C) (hconn : G.Connected) (hp : IsPeak G u)
    (r : ℕ) (hr : 2 ≤ r) (hd : r ≤ G.dist u v) :
    ∃ T : Finset V, (↑T : Set V) ⊆ C ∧ G.IsIndepSet T ∧
      (∀ z ∈ T, G.dist u z < r) ∧ (r+2)/3 ≤ T.card := by
  classical
  obtain ⟨p,hpdist⟩ := hconn.exists_walk_length_eq_dist u v
  let s := (r-1)/3
  have hcount : (r+2)/3 = s+1 := by unfold s; omega
  have hbound : 3*s+1 ≤ r := by unfold s; omega
  by_cases hu : u ∈ C
  · obtain ⟨T,ht,htc,htf,hball⟩ :=
      path_strip hc p hpdist 2 s (by intro i hi; omega)
    have hfar (w : V) (hw : w ∈ T) : 1 < G.dist w u := by
      rw [G.dist_comm]
      exact (hball w hw).1
    have hn : u ∉ T := fun h => by simpa using hfar u h
    refine ⟨insert u T,?_,insert_free htf hfar,?_,?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz'
      · exact hu
      exact htc hz'
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz'
      · rw [G.dist_self]; omega
      have hh := hball z hz'
      omega
    · rw [card_insert_of_notMem hn,ht,hcount]
  obtain ⟨a,b,ha,hb,hne,hn⟩ := peak_fork hconn hp (hr.trans hd)
  have hca := (hc ha).resolve_left hu
  have hcb := (hc hb).resolve_left hu
  obtain ⟨T,ht,htc,htf,hball⟩ :=
    path_strip hc p hpdist 3 (s-1) (by intro i hi; omega)
  have hfar (z : V) (hz : G.Adj u z) (w : V) (hw : w ∈ T) :
      1 < G.dist w z := by
    have hh := hconn.dist_triangle (u:=u) (v:=z) (w:=w)
    rw [dist_eq_one_iff_adj.mpr hz, G.dist_comm (u:=z) (v:=w)] at hh
    have hb' := hball w hw
    omega
  have hfa (w : V) (hw : w ∈ insert b T) : 1 < G.dist w a := by
    rcases mem_insert.mp hw with rfl | hw'
    · rw [G.dist_comm]
      exact hconn.one_lt_dist_of_ne_of_not_adj hne hn
    exact hfar a ha w hw'
  have hna : a ∉ insert b T := fun h => by simpa using hfa a h
  have hnb : b ∉ T := fun h => by simpa using hfar b hb b h
  refine ⟨insert a (insert b T),?_,insert_free (insert_free htf (hfar b hb)) hfa,?_,?_⟩
  · intro z hz
    simp only [mem_coe,mem_insert] at hz
    rcases hz with rfl | rfl | hz
    · exact hca
    · exact hcb
    exact htc hz
  · intro z hz
    simp only [mem_insert] at hz
    rcases hz with rfl | rfl | hz
    · rw [dist_eq_one_iff_adj.mpr ha]; omega
    · rw [dist_eq_one_iff_adj.mpr hb]; omega
    have hh := hball z hz
    omega
  · rw [card_insert_of_notMem hna,card_insert_of_notMem hnb,ht]
    omega

/-- A common capacity bound for arbitrarily many separated peak balls. -/
theorem sum_peak_balls {g : ℕ} (hc : G.IsVertexCover C) (hconn : G.Connected)
    (hcap : ∀ T : Finset V, (↑T : Set V) ⊆ C → G.IsIndepSet T → T.card ≤ g)
    (S : Finset V) (hs : 2 ≤ S.card) (hp : ∀ x ∈ S, IsPeak G x)
    (r : V → ℕ) (hr : ∀ x ∈ S, 2 ≤ r x)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r x + r y ≤ G.dist x y) :
    ∑ x ∈ S, (r x+2)/3 ≤ g := by
  classical
  have hex (x : V) : ∃ T : Finset V, x ∈ S →
      (↑T : Set V) ⊆ C ∧ G.IsIndepSet T ∧
      (∀ z ∈ T, G.dist x z < r x) ∧ (r x+2)/3 ≤ T.card := by
    by_cases hx : x ∈ S
    · obtain ⟨y,hy,hne⟩ := S.exists_mem_ne hs x
      have hh := hsep x hx y hy hne.symm
      obtain ⟨T,ht⟩ := open_peak hc hconn (hp x hx) (r x) (hr x hx)
        (show r x ≤ G.dist x y by omega)
      exact ⟨T,fun _ => ht⟩
    exact ⟨∅,fun h => False.elim (hx h)⟩
  let B (x : V) := (hex x).choose
  have hb (x : V) (hx : x ∈ S) : (↑(B x) : Set V) ⊆ C ∧ G.IsIndepSet (B x) ∧
      (∀ z ∈ B x, G.dist x z < r x) ∧ (r x+2)/3 ≤ (B x).card :=
    (hex x).choose_spec hx
  have cross (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S) (hne : x ≠ y)
      (z : V) (hz : z ∈ B x) (w : V) (hw : w ∈ B y) : 1 < G.dist z w := by
    have hu := (hb x hx).2.2.1 z hz
    have hv := (hb y hy).2.2.1 w hw
    have h := hsep x hx y hy hne
    have h1 := hconn.dist_triangle (u:=x) (v:=z) (w:=y)
    have h2 := hconn.dist_triangle (u:=z) (v:=w) (w:=y)
    rw [G.dist_comm (u:=w) (v:=y)] at h2
    omega
  have hdis : Set.PairwiseDisjoint (↑S : Set V) B := by
    intro x hx y hy he
    refine disjoint_left.mpr ?_
    intro z hz hzy
    have h := cross x hx y hy he z hz z hzy
    rw [G.dist_self] at h
    omega
  have hsub : (↑(S.biUnion B) : Set V) ⊆ C := by
    intro z hz
    obtain ⟨x,hx,hzx⟩ := mem_biUnion.mp hz
    exact (hb x hx).1 hzx
  have hind : G.IsIndepSet (↑(S.biUnion B) : Set V) := by
    intro z hz w hw hzw hadj
    obtain ⟨x,hx,hzx⟩ := mem_biUnion.mp hz
    obtain ⟨y,hy,hwy⟩ := mem_biUnion.mp hw
    by_cases e : x = y
    · subst y
      exact (hb x hx).2.1 hzx hwy hzw hadj
    have h := cross x hx y hy e z hzx w hwy
    rw [dist_eq_one_iff_adj.mpr hadj] at h
    omega
  have ht := hcap _ hsub hind
  rw [card_biUnion hdis] at ht
  exact (sum_le_sum (fun x hx => (hb x hx).2.2.2)).trans ht

/-- At five peaks, a lower bound 2g−1−W on all ten distances forces
5W ≥ 4(g−1), for any fixed cover of capacity g ≥ 2. -/
theorem five_separation {g W : ℕ} (hg : 2 ≤ g) (hc : G.IsVertexCover C)
    (hconn : G.Connected)
    (hcap : ∀ T : Finset V, (↑T : Set V) ⊆ C → G.IsIndepSet T → T.card ≤ g)
    (S : Finset V) (hs : S.card = 5) (hp : ∀ x ∈ S, IsPeak G x)
    (hd : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2*g-1-W ≤ G.dist x y) :
    4*(g-1) ≤ 5*W := by
  classical
  by_contra hn
  by_cases h2 : g = 2
  · subst g
    have h := separated_peaks_g2 hconn hc hcap S hp
      (fun x hx y hy hxy => by have := hd x hx y hy hxy; omega)
    omega
  by_cases hsmall : g ≤ 4
  · have h := sum_peak_balls hc hconn hcap S (by omega) hp (fun _ => 2)
      (fun _ _ => le_rfl) (fun x hx y hy hxy => by have := hd x hx y hy hxy; omega)
    simp [hs] at h
    omega
  let s := g/5
  let q := g%5
  have hq : q ≤ 4 := by unfold q; omega
  have hspos : 1 ≤ s := by unfold s; omega
  have hdec : g = 5*s+q := by unfold s q; omega
  obtain ⟨A,hsub,ha⟩ := exists_subset_card_eq (show q+1 ≤ S.card by omega)
  let r (x : V) := if x ∈ A then 3*s+1 else max 2 (3*s-2)
  have hr (x : V) (_ : x ∈ S) : 2 ≤ r x := by unfold r; split <;> omega
  have hev (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S) (hne : x ≠ y) :
      r x + r y ≤ G.dist x y := by
    have h := hd x hx y hy hne
    have hbig (hxa : x ∈ A) (hya : y ∈ A) : 1 ≤ q := by
      have htwo : 1 < A.card := one_lt_card.mpr ⟨x,hxa,y,hya,hne⟩
      omega
    unfold r
    split <;> split
    · rename_i hxa hya
      have := hbig hxa hya
      omega
    all_goals omega
  have h := sum_peak_balls hc hconn hcap S (by omega) hp r hr hev
  have hscore (x : V) : (r x+2)/3 = s + (if x ∈ A then 1 else 0) := by
    unfold r
    split <;> omega
  simp_rw [hscore] at h
  have hf : S.filter (fun x => x ∈ A) = A := by
    ext x
    simp only [mem_filter]
    exact ⟨And.right,fun hx => ⟨hsub hx,hx⟩⟩
  rw [sum_add_distrib, sum_const, smul_eq_mul, sum_boole, hf, hs, ha, Nat.cast_id] at h
  omega

#print axioms path_strip
#print axioms open_peak
#print axioms sum_peak_balls
#print axioms five_separation
end Centers
