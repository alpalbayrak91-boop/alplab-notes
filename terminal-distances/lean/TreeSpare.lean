import Tree
import Spare
namespace Terminals.Tree
open SimpleGraph Centers
noncomputable section
set_option autoImplicit false
universe u
variable {V : Type u} {G : SimpleGraph V} {J A : Finset V}

private theorem next (L : Linked G J) (sub : A ⊆ J) (ne : A.Nonempty)
    (miss : A ≠ J) (k b : ℕ)
    (ok : b+3*J.card ≤ k+3*A.card ∨
      b+3*J.card ≤ k+3*A.card+1 ∧ Reserve G J A) :
    ∃ x ∈ A, ∃ y ∈ J, y ∉ A ∧ G.dist x y ≤ 3 ∧
     (b+G.dist x y+3*J.card ≤ k+3*(A.card+1) ∨
      b+G.dist x y+3*J.card ≤ k+3*(A.card+1)+1 ∧
        ∃ z ∈ J, ∃ w ∈ J, z ≠ w ∧ G.dist z w ≤ 2 ∧ w ∉ A ∧ w ≠ y) := by
  obtain ⟨x,hx,y,hy,ny,dist⟩ := L A sub ne miss
  rcases ok with budget|⟨budget,z,hz,w,hw,e,d,nw⟩
  · exact ⟨x,hx,y,hy,ny,dist,.inl (by omega)⟩
  by_cases zA : z ∈ A
  · exact ⟨z,zA,w,hw,nw,by omega,.inl (by omega)⟩
  refine ⟨x,hx,y,hy,ny,dist,.inr ⟨by omega,?_⟩⟩
  by_cases eq : w=y
  · subst y
    exact ⟨w,hw,z,hz,e.symm,by rw [G.dist_comm]; exact d,zA,e⟩
  exact ⟨z,hz,w,hw,e,d,nw,eq⟩

private lemma step_eq {i : ℕ} (p : 0 < i) : i+1-1=i-1+1 := by omega

private theorem grow {A : Finset V} (conn : G.Connected) (L : Linked G J) (sub : A ⊆ J)
    (ne : A.Nonempty) (k b : ℕ) (h : Cert G (↑A : Set V) 0 0 b (A.card-1))
    (ind : G.IsIndepSet J) (blo : 2*(A.card-1) ≤ b) (bhi : b ≤ 3*(A.card-1))
    (ok : b+3*J.card ≤ k+3*A.card ∨
      b+3*J.card ≤ k+3*A.card+1 ∧ Reserve G J A) :
    ∃ c : ℕ, Cert G (↑J : Set V) 0 0 c (J.card-1) ∧ c ≤ k ∧
        2*(J.card-1) ≤ c ∧ c ≤ 3*(J.card-1) := by
  classical
  by_cases done : A = J
  · subst A
    rcases ok with budget|⟨_,_,_,_,hw,_,_,nw⟩
    · exact ⟨b,h,by omega,blo,bhi⟩
    exact (nw hw).elim
  obtain ⟨x,hx,y,hy,ny,high,H⟩ := next L sub ne done k b ok
  have xy : x ≠ y := by rintro rfl; exact ny hx
  have low : 2 ≤ G.dist x y := conn.one_lt_dist_of_ne_of_not_adj xy (ind (sub hx) hy xy)
  have ap := Finset.card_pos.mpr ne
  have E : Cert G (↑(insert y A) : Set V) 0 0 (b+G.dist x y) ((insert y A).card-1) := by
    have H0 := h.extend (B:={y}) (k:=G.dist x y) conn low high le_rfl (by simp) (z:=x) hx
      (by simp [G.dist_comm (u:=y) (v:=x)])
    rw [Finset.coe_insert,Set.insert_eq,Set.union_comm,Finset.card_insert_of_notMem ny,
      step_eq ap]
    exact H0
  refine grow conn L (Finset.insert_subset hy sub) (Finset.insert_nonempty _ _) k _ E ind ?_ ?_ ?_
  · rw [Finset.card_insert_of_notMem ny]; omega
  · rw [Finset.card_insert_of_notMem ny]; omega
  rw [Finset.card_insert_of_notMem ny]
  rcases H with b0|⟨b0,z,hz,w,hw,e,d,nw,wy⟩
  · exact .inl b0
  exact .inr ⟨b0,z,hz,w,hw,e,d,by simp [wy,nw]⟩
termination_by J.card-A.card
decreasing_by
  classical
  rw [Finset.card_insert_of_notMem ny]
  have lt := Finset.card_lt_card (show A ⊂ J from ⟨sub, fun ht => done (Finset.Subset.antisymm sub ht)⟩)
  omega


def Cheap (G : SimpleGraph V) (J : Finset V) (h : ℕ) :=
  ∃ b : ℕ, Cert G (↑J : Set V) 0 0 b (J.card-1) ∧ b+2 ≤ 3*(h-1) ∧
    2*(J.card-1) ≤ b ∧ b ≤ 3*(J.card-1)

theorem spare_card (conn : G.Connected) (L : Linked G J) (ne : J.Nonempty)
    (ind : G.IsIndepSet J) {h : ℕ} (size : J.card < h) : Cheap G J h := by
  obtain ⟨x,hx⟩ := ne
  have hp := Finset.card_pos.mpr (show J.Nonempty from ⟨x,hx⟩)
  have H := grow (A:={x}) conn L (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty x)
    (3*(J.card-1)) 0 (by rw [Finset.card_singleton];apply Cert.start;simp) ind
      (by simp) (by simp) (.inl (by rw [Finset.card_singleton]; omega))
  obtain ⟨b,c,hb,lo,hi⟩ := H
  exact ⟨b,c,by omega,lo,hi⟩

theorem spare_two (conn : G.Connected) (L : Linked G J)
    (ind : G.IsIndepSet J)
    {x y : V} (hx : x ∈ J) (hy : y ∈ J) (ne : x ≠ y) (d : G.dist x y ≤ 2)
    (more : ∃ z ∈ J, ∃ w ∈ J, z ≠ w ∧ G.dist z w ≤ 2 ∧ w ≠ x ∧ w ≠ y) :
    Cheap G J J.card := by
  classical
  let A : Finset V := {x,y}
  have sub : A ⊆ J := Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
  have size : A.card = 2 := by simp [A,ne]
  have H := Finset.card_le_card sub

  have init : Cert G (↑A : Set V) 0 0 2 (A.card-1) := by
    have one : Cert G ({x} : Set V) 0 0 0 0 := Cert.start (by simp)
    have h := one.extend (B:={y}) (k:=2) conn le_rfl (by decide) le_rfl (by simp) (z:=x) rfl
      (by simpa only [Set.mem_singleton_iff, forall_eq,G.dist_comm (u:=y) (v:=x)] using d)
    rw [size]
    simpa [A,Set.pair_comm y x] using h
  obtain ⟨z,hz,w,hw,e,dw,wx,wy⟩ := more
  obtain ⟨b,c,hb,lo,hi⟩ := grow (A:=A) conn L sub (Finset.insert_nonempty x {y})
    (3*J.card-5) 2 init ind (by omega) (by omega)
    (.inr ⟨by omega,z,hz,w,hw,e,dw,by simp [A,wx,wy]⟩)
  exact ⟨b,c,by omega,lo,hi⟩
end
end Terminals.Tree
