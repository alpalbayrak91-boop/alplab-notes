import PeakBase
import PeakRounding
namespace SimpleGraph
set_option autoImplicit false
set_option maxHeartbeats 2700000
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- At a local maximum in the fixed independent set, the first two layers
supply two mutually non-adjacent neighbours. Attach the remaining tail. -/
private theorem peak_inside (G : SimpleGraph α) [DecidableRel G.Adj]
    (hconn : G.Connected) {u v : α} (hdu : ∀ w, G.Adj u w → G.degree w ≤ G.degree u) (hd2 : 2 ≤ G.dist u v)
    {I : Finset α} (hI_ind : G.IsIndepSet (I : Set α)) (r : ℕ) (hr : 2 ≤ r) (hrd : r ≤ G.dist u v)
    (huI : u ∈ I) :
    ∃ J : Finset α, Disjoint I J ∧ G.IsIndepSet (J : Set α) ∧
       (∀ a ∈ J, G.dist u a < r) ∧ r+2 ≤ 3*J.card := by
  open scoped Classical in
  obtain ⟨p, hp⟩ := (hconn.preconnected u v).exists_walk_length_eq_dist
  have hplen : 2 ≤ p.length := by omega
  let x₁ : α := p.getVert 1
  let x₂ : α := p.getVert 2
  have h0eq : p.getVert 0 = u := p.getVert_zero
  have hadj01 : G.Adj u x₁ := by
    simpa [h0eq, x₁] using p.adj_getVert_succ (i := 0) (by omega)
  have hadj12 : G.Adj x₁ x₂ := by
    simpa [x₁, x₂] using p.adj_getVert_succ (i := 1) (by omega)
  have hdist1 : G.dist u x₁ = 1 := dist_getVert_eq_of_shortest p hp (by omega)
  have hdist2 : G.dist u x₂ = 2 := dist_getVert_eq_of_shortest p hp (by omega)
  have hx₁I : x₁ ∉ I := fun hx₁ =>
    hI_ind (Finset.mem_coe.mpr huI) (Finset.mem_coe.mpr hx₁) (G.ne_of_adj hadj01) hadj01
  let z := r-1
  have hz : z ≤ p.length := by unfold z; omega
  have htail : ∃ S_tail : Finset ℕ,
      (∀ j ∈ S_tail, 3 ≤ j ∧ j ≤ z) ∧
      (∀ j ∈ S_tail, p.getVert j ∉ I) ∧
      (∀ i ∈ S_tail, ∀ j ∈ S_tail, i + 1 ≠ j) ∧
      z ≤ 3 * S_tail.card + 3 := by
    by_cases hd3 : 3 ≤ z
    · let P_tail : ℕ → Prop := fun i => i ≤ z - 3 ∧ p.getVert (i + 3) ∈ I
      have hno_tail : ∀ i, ¬ (P_tail i ∧ P_tail (i + 1)) := by
        intro i ⟨⟨_, hiI⟩, ⟨hi1, hi1I⟩⟩
        have hadj : G.Adj (p.getVert (i + 3)) (p.getVert (i + 4)) := by
          simpa [Nat.add_assoc] using p.adj_getVert_succ (i := i + 3) (by omega)
        exact hI_ind (Finset.mem_coe.mpr hiI) (Finset.mem_coe.mpr (by simpa [Nat.add_assoc] using hi1I))
          (G.ne_of_adj hadj) hadj
      obtain ⟨S_raw, hle_raw, havoid_raw, hnonadj_raw, hcard_raw⟩ :=
        exists_indep_avoiding_nat P_tail hno_tail (z - 3)
      let S_tail : Finset ℕ := S_raw.image (· + 3)
      have hcard_eq : S_tail.card = S_raw.card :=
        Finset.card_image_of_injective S_raw (fun a b hab => by omega)
      refine ⟨S_tail, ?_, ?_, ?_, ?_⟩
      · intro j hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        have := hle_raw i hi; omega
      · intro j hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        intro hmem
        exact havoid_raw i hi ⟨hle_raw i hi, hmem⟩
      · intro i hi j hj
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj
        have := hnonadj_raw a ha b hb; omega
      · rw [hcard_eq]; omega
    · exact ⟨∅, by simp, by simp, by simp, by omega⟩
  obtain ⟨S_tail, hTail_bounds, hTail_avoid, hTail_nonadj, hTail_card⟩ := htail
  have h1notTail : 1 ∉ S_tail := fun h => by have := (hTail_bounds 1 h).1; omega
  let S : Finset ℕ := insert 1 S_tail
  let J : Finset α := S.image p.getVert
  have hSle : ∀ i ∈ S, i ≤ p.length := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · omega
    · exact (hTail_bounds i hi').2.trans hz
  have hinj : Set.InjOn p.getVert (S : Set ℕ) := by
    intro i hi j hj hij
    have di := dist_getVert_eq_of_shortest p hp (hSle i hi)
    have dj := dist_getVert_eq_of_shortest p hp (hSle j hj)
    rw [← di, ← dj, hij]
  have hJcard : J.card = S_tail.card + 1 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_insert_of_notMem h1notTail]
  have hdisj : Disjoint I J := by
    rw [Finset.disjoint_right]
    intro x hx
    obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hx
    rcases Finset.mem_insert.mp hiS with rfl | hi'
    · exact hx₁I
    · exact hTail_avoid i hi'
  have hJind : G.IsIndepSet (J : Set α) := by
    intro x hx y hy hxy hadj
    obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    have di := dist_getVert_eq_of_shortest p hp (hSle i hiS)
    have dj := dist_getVert_eq_of_shortest p hp (hSle j hjS)
    have h1 := dist_le_succ_of_adj (hconn.preconnected u (p.getVert i)) hadj
    have h2 := dist_le_succ_of_adj (hconn.preconnected u (p.getVert j)) hadj.symm
    rw [di, dj] at h1 h2
    have hij : i ≠ j := fun h => hxy (congrArg p.getVert h)
    rcases Finset.mem_insert.mp hiS with rfl | hi' <;>
    rcases Finset.mem_insert.mp hjS with rfl | hj'
    · exact hij rfl
    · have := (hTail_bounds j hj').1; omega
    · have := (hTail_bounds i hi').1; omega
    · have hne1 := hTail_nonadj i hi' j hj'
      have hne2 := hTail_nonadj j hj' i hi'
      omega
  by_contra hlt
  have bad : False := by
    have hsub : ∀ w ∈ (G.neighborFinset u).erase x₁, w ∈ G.neighborFinset x₁ := by
      intro w hw
      have hwx₁ : w ≠ x₁ := (Finset.mem_erase.mp hw).1
      have huw : G.Adj u w := (G.mem_neighborFinset u w).mp (Finset.mem_erase.mp hw).2
      have hw_dist : G.dist u w ≤ 1 := by
        have := G.dist_le (Walk.cons huw Walk.nil)
        simpa using this
      have hwI : w ∉ I := fun hmem =>
        hI_ind (Finset.mem_coe.mpr huI) (Finset.mem_coe.mpr hmem) (G.ne_of_adj huw) huw
      have hwJ : w ∉ J := by
        intro hmem
        obtain ⟨j, hjS, hjw⟩ := Finset.mem_image.mp hmem
        rcases Finset.mem_insert.mp hjS with rfl | hj'
        · exact hwx₁ hjw.symm
        · have dj := dist_getVert_eq_of_shortest p hp ((hTail_bounds j hj').2.trans hz)
          have hj3 := (hTail_bounds j hj').1
          rw [hjw] at dj
          omega
      by_contra hnotadj
      have hwx₁_nadj : ¬ G.Adj x₁ w := fun h => hnotadj ((G.mem_neighborFinset x₁ w).mpr h)
      have hdisj' : Disjoint I (insert w J) := by
        rw [Finset.disjoint_insert_right]
        exact ⟨hwI, hdisj⟩
      have hind' : G.IsIndepSet ((insert w J : Finset α) : Set α) := by
        intro a ha b hb hab hadj
        have ha' := Finset.mem_insert.mp (Finset.mem_coe.mp ha)
        have hb' := Finset.mem_insert.mp (Finset.mem_coe.mp hb)
        rcases ha' with rfl | haJ <;> rcases hb' with rfl | hbJ
        · exact hab rfl
        · obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp hbJ
          rcases Finset.mem_insert.mp hjS with rfl | hj'
          · exact hwx₁_nadj hadj.symm
          · have dj := dist_getVert_eq_of_shortest p hp ((hTail_bounds j hj').2.trans hz)
            have hstep := dist_le_succ_of_adj (hconn.preconnected u a) hadj
            have hj3 := (hTail_bounds j hj').1
            omega
        · obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp haJ
          rcases Finset.mem_insert.mp hiS with rfl | hi'
          · exact hwx₁_nadj hadj
          · have di := dist_getVert_eq_of_shortest p hp ((hTail_bounds i hi').2.trans hz)
            have hstep := dist_le_succ_of_adj (hconn.preconnected u b) hadj.symm
            have hi3 := (hTail_bounds i hi').1
            omega
        · exact hJind (Finset.mem_coe.mpr haJ) (Finset.mem_coe.mpr hbJ) hab hadj
      apply hlt
      refine ⟨insert w J, hdisj', hind', ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxJ
        · omega
        obtain ⟨j,hjS,rfl⟩ := Finset.mem_image.mp hxJ
        rw [dist_getVert_eq_of_shortest p hp (hSle j hjS)]
        rcases Finset.mem_insert.mp hjS with rfl | hj'
        · omega
        have := (hTail_bounds j hj').2
        unfold z at this
        omega
      · rw [Finset.card_insert_of_notMem hwJ]
        unfold z at hTail_card
        omega
    let A : Finset α := (G.neighborFinset u).erase x₁
    let B : Finset α := {u, x₂}
    have hAB_sub : A ∪ B ⊆ G.neighborFinset x₁ := by
      intro w hw
      rcases Finset.mem_union.mp hw with hwA | hwB
      · exact hsub w hwA
      · simp only [B, Finset.mem_insert, Finset.mem_singleton] at hwB
        rcases hwB with hw | hw
        · rw [hw]; exact (G.mem_neighborFinset x₁ u).mpr hadj01.symm
        · rw [hw]; exact (G.mem_neighborFinset x₁ x₂).mpr hadj12
    have hAB_disj : Disjoint A B := by
      rw [Finset.disjoint_right]
      intro w hwB hwA
      have huw : G.Adj u w := (G.mem_neighborFinset u w).mp (Finset.mem_erase.mp hwA).2
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hwB
      rcases hwB with hwu | hwx₂
      · subst hwu; exact G.loopless.irrefl w huw
      · rw [hwx₂] at huw
        have hle1 : G.dist u x₂ ≤ 1 := by simpa using G.dist_le (Walk.cons huw Walk.nil)
        omega
    have hux₂ : u ≠ x₂ := by
      intro h; rw [h, G.dist_self] at hdist2; omega
    have hBcard : B.card = 2 := Finset.card_pair hux₂
    have hx₁_mem : x₁ ∈ G.neighborFinset u := (G.mem_neighborFinset u x₁).mpr hadj01
    have hAcard : A.card = G.degree u - 1 := by
      rw [Finset.card_erase_of_mem hx₁_mem, G.card_neighborFinset_eq_degree]
    have hdeg_pos : 1 ≤ G.degree u := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.one_le_card.mpr ⟨x₁, hx₁_mem⟩
    have hdeg_le : A.card + B.card ≤ G.degree x₁ := by
      calc A.card + B.card = (A ∪ B).card := (Finset.card_union_of_disjoint hAB_disj).symm
        _ ≤ (G.neighborFinset x₁).card := Finset.card_le_card hAB_sub
        _ = G.degree x₁ := G.card_neighborFinset_eq_degree x₁
    have hmax := hdu x₁ hadj01
    omega
  exact bad

omit [Fintype α] in
private theorem peak_outside (G : SimpleGraph α) (hconn : G.Connected)
    (I : Finset α) (hI_ind : G.IsIndepSet (I : Set α)) (u v : α) (r : ℕ)
    (hr : r ≤ G.dist u v) (hu : u ∉ I) :
    ∃ J : Finset α, Disjoint I J ∧ G.IsIndepSet (J : Set α) ∧
       (∀ a ∈ J, G.dist u a < r) ∧ r ≤ 3*J.card := by
  classical
  by_cases h0 : r=0
  · exact ⟨∅,Finset.disjoint_empty_right _,fun _ ha => False.elim (Finset.notMem_empty _ (Finset.mem_coe.mp ha)),by simp,by simp [h0]⟩
  obtain ⟨p,hp⟩ := hconn.exists_walk_length_eq_dist u v
  let P : ℕ → Prop := fun i => i ≤ p.length ∧ p.getVert i ∈ I
  have hno : ∀ i, ¬ (P i ∧ P (i + 1)) := by
    intro i ⟨⟨_, hiI⟩, ⟨hi1, hi1I⟩⟩
    have hadj : G.Adj (p.getVert i) (p.getVert (i + 1)) :=
      p.adj_getVert_succ (by omega)
    exact hI_ind (Finset.mem_coe.mpr hiI) (Finset.mem_coe.mpr hi1I)
      (G.ne_of_adj hadj) hadj
  let Q : ℕ → Prop := fun i => i = 0 ∨ P (i-1)
  have nope : ∀ i, ¬ (Q i ∧ Q (i+1)) := by
    intro i ⟨ha,hb⟩
    have hh : P i := by simpa [Q] using hb
    rcases ha with rfl|a
    · exact hu (by simpa using hh.2)
    exact hno (i-1) ⟨a,by
      by_cases hh0 : i=0
      · subst i
        exact False.elim (hu (by simpa using hh.2))
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)]⟩
  obtain ⟨R,leR,avR,naR,cardR⟩ := exists_indep_avoiding_nat Q nope r
  let S := R.image (·-1)
  have pos (i) (hi : i ∈ R) : 0 < i := by
    have h : i ≠ 0 := fun h => avR i hi (.inl h)
    omega
  have hScard : r ≤ 3*S.card := by
    have inj : Set.InjOn (·-1) (R : Set ℕ) := by
      intro i hi j hj h
      have := pos i hi
      have := pos j hj
      change i - 1 = j - 1 at h
      omega
    rwa [show S.card = R.card from Finset.card_image_of_injOn inj]
  have hSle0 : ∀ i ∈ S, i ≤ r-1 := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    have := leR j hj
    omega
  have hSavoid : ∀ i ∈ S, ¬ P i := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact fun h => avR j hj (.inr h)
  have hSnonadj : ∀ i ∈ S, ∀ j ∈ S, i+1 ≠ j := by
    intro i hi j hj
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hj
    have := pos a ha
    have := pos b hb
    have := naR a ha b hb
    omega
  have hSle : ∀ i ∈ S, i ≤ p.length := fun i hi => by have := hSle0 i hi; omega
  let J : Finset α := S.image p.getVert
  have hinj : Set.InjOn p.getVert (S : Set ℕ) := by
    intro i hi j hj hij
    have di := dist_getVert_eq_of_shortest p hp (hSle i hi)
    have dj := dist_getVert_eq_of_shortest p hp (hSle j hj)
    rw [← di, ← dj, hij]
  have hJcard : J.card = S.card := Finset.card_image_of_injOn hinj
  have hdisj : Disjoint I J := by
    rw [Finset.disjoint_right]
    intro x hx
    obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hx
    intro hiI
    exact hSavoid i hiS ⟨hSle i hiS, hiI⟩
  have hJind : G.IsIndepSet (J : Set α) := by
    intro x hx y hy hxy hadj
    obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    have di := dist_getVert_eq_of_shortest p hp (hSle i hiS)
    have dj := dist_getVert_eq_of_shortest p hp (hSle j hjS)
    have h1 := dist_le_succ_of_adj (hconn.preconnected u (p.getVert i)) hadj
    have h2 := dist_le_succ_of_adj (hconn.preconnected u (p.getVert j)) hadj.symm
    rw [di, dj] at h1 h2
    have hij : i ≠ j := fun h => hxy (congrArg p.getVert h)
    have hne1 := hSnonadj i hiS j hjS
    have hne2 := hSnonadj j hjS i hiS
    omega

  refine ⟨J,hdisj,hJind,?_,by omega⟩
  intro x hx
  obtain ⟨i,hiS,rfl⟩ := Finset.mem_image.mp hx
  rw [dist_getVert_eq_of_shortest p hp (hSle i hiS)]
  have := hSle0 i hiS
  omega
omit [Fintype α] [DecidableEq α] in
private theorem separate (G : SimpleGraph α) (h : G.Connected) {u v x y : α} {i j : ℕ}
    (huv : i+j ≤ G.dist u v) (hx : G.dist u x < i) (hy : G.dist v y < j) :
    x ≠ y ∧ ¬ G.Adj x y := by
  have t1 : G.dist u v ≤ G.dist u x + G.dist x v := h.dist_triangle
  have t2 : G.dist x v ≤ G.dist x y + G.dist y v := h.dist_triangle
  rw [show G.dist v y = G.dist y v from G.dist_comm] at hy
  constructor
  · intro e; subst y; omega
  · intro e
    have := G.dist_le (Walk.cons e Walk.nil)
    simp only [Walk.length_cons,Walk.length_nil] at this
    omega

omit [Fintype α] in
private theorem join_sets (G : SimpleGraph α) {U V : Finset α}
    (hu : G.IsIndepSet (U : Set α)) (hv : G.IsIndepSet (V : Set α))
    (cross : ∀ x ∈ U, ∀ y ∈ V, x ≠ y ∧ ¬G.Adj x y) :
    G.IsIndepSet ((U ∪ V : Finset α) : Set α) ∧ (U ∪ V).card = U.card + V.card := by
  constructor
  · intro x hx y hy hxy e
    rcases Finset.mem_union.mp hx with a|a <;> rcases Finset.mem_union.mp hy with b|b
    · exact hu a b hxy e
    · exact (cross _ a _ b).2 e
    · exact (cross _ b _ a).2 e.symm
    · exact hv a b hxy e
  · exact Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ a b => (cross _ a _ b).1 rfl)

end SimpleGraph
namespace SimpleGraph
set_option autoImplicit false
set_option maxHeartbeats 2700000
variable {α : Type*} [Fintype α] [DecidableEq α]

private def score (I : Finset α) (u : α) (r : ℕ) : ℕ :=
  if u ∈ I then (if r < 2 then 0 else (r+4)/3) else (r+2)/3

omit [Fintype α] in
private theorem score_cap (I : Finset α) (u : α) : AlpPeak.Cap (score I u) := by
  constructor
  · intro r hr
    unfold score
    split
    · split <;> omega
    omega
  · unfold score
    split <;> simp

private theorem peak_ball (G : SimpleGraph α) [DecidableRel G.Adj]
    (hconn : G.Connected) {u v : α} (hdu : ∀ w, G.Adj u w → G.degree w ≤ G.degree u)
    (hd2 : 2 ≤ G.dist u v) {I : Finset α} (hI : G.IsIndepSet (I : Set α))
    (r : ℕ) (hrd : r ≤ G.dist u v) :
    ∃ J : Finset α, Disjoint I J ∧ G.IsIndepSet (J : Set α) ∧
       (∀ a ∈ J, G.dist u a < r) ∧ score I u r ≤ J.card := by
  by_cases hu : u ∈ I
  · by_cases hr : 2 ≤ r
    · obtain ⟨J,d,h,z,c⟩ := peak_inside G hconn hdu hd2 hI r hr hrd hu
      refine ⟨J,d,h,z,?_⟩
      simp only [score,ite_eq_left hu,ite_eq_right (not_lt.mpr hr)]
      omega
    exact ⟨∅,Finset.disjoint_empty_right _,fun _ ha => False.elim
      (Finset.notMem_empty _ (Finset.mem_coe.mp ha)),by simp,by simp [score,hu,lt_of_not_ge hr]⟩
  obtain ⟨J,d,h,z,c⟩ := peak_outside G hconn I hI u v r hrd hu
  refine ⟨J,d,h,z,?_⟩
  rw [score, ite_eq_right hu]
  omega

/-- Sharp perimeter bound for three distinct local maxima of the degree function. -/
theorem local_peak_perimeter (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) {u v w : α}
    (hu : ∀ x, G.Adj u x → G.degree x ≤ G.degree u)
    (hv : ∀ x, G.Adj v x → G.degree x ≤ G.degree v)
    (hw : ∀ x, G.Adj w x → G.degree x ≤ G.degree w)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) :
    G.dist u v + G.dist u w + G.dist v w + 3 ≤
      6 * (G.largestInducedBipartiteSubgraphSize - G.indepNum) := by
  have a := dist_add_two_local_peaks G h hu hv uv
  have b := dist_add_two_local_peaks G h hu hw uw
  have c := dist_add_two_local_peaks G h hv hw vw
  by_cases da : 2 ≤ G.dist u v
  case neg => omega
  by_cases db : 2 ≤ G.dist u w
  case neg => omega
  by_cases dc : 2 ≤ G.dist v w
  case neg => omega
  obtain ⟨I,hI,hi⟩ := exists_max_indepSet G
  have clean {x y : α} (dx : ∀ t, G.Adj x t → G.degree t ≤ G.degree x)
      (dy : ∀ t, G.Adj y t → G.degree t ≤ G.degree y) (d : 2 ≤ G.dist x y)
      (eq : G.dist x y + 2 = 3 * (G.largestInducedBipartiteSubgraphSize - G.indepNum)) :
      0 < score I x 1 ∧ 0 < score I y 1 := by
    have hx : x ∉ I := by
      intro hx
      have := dist_add_three_of_local_peak_in_indep G h dx d hI hi hx
      omega
    have hy : y ∉ I := by
      intro hy
      rw [show G.dist x y = G.dist y x from G.dist_comm] at d eq
      have := dist_add_three_of_local_peak_in_indep G h dy d hI hi hy
      omega
    simp [score,hx,hy]
  refine AlpPeak.perimeter a b c (clean hu hv da) (clean hu hw db) (clean hv hw dc)
    (score_cap I u) (score_cap I v) (score_cap I w) ?_
  intro i j k hij hik hjk
  obtain ⟨A,hIA,hA,da',ca⟩ := peak_ball G h hu da hI i (by omega)
  obtain ⟨B,hIB,hB,db',cb⟩ := peak_ball G h hv dc hI j (by omega)
  rw [show G.dist u w = G.dist w u from G.dist_comm] at db
  obtain ⟨C,hIC,hC,dc',cc⟩ := peak_ball G h hw db hI k
    (by rw [show G.dist w u = G.dist u w from G.dist_comm]; omega)
  obtain ⟨hab,cab⟩ := join_sets G hA hB (fun x hx y hy => separate G h hij (da' x hx) (db' y hy))
  have cross : ∀ x ∈ A ∪ B, ∀ y ∈ C, x ≠ y ∧ ¬G.Adj x y := by
    intro x hx y hy
    rcases Finset.mem_union.mp hx with ax|bx
    · exact separate G h hik (da' x ax) (dc' y hy)
    exact separate G h hjk (db' x bx) (dc' y hy)
  obtain ⟨habc,cabc⟩ := join_sets G hab hC cross
  have hd : Disjoint I (A ∪ B ∪ C) := by simp [hIA,hIB,hIC]
  have hge := largestInducedBipartiteSubgraphSize_ge_add_indep G hd hI habc
  omega

#print axioms local_peak_perimeter
end SimpleGraph
