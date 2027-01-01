import Centers
import Fair

namespace Terminals
open SimpleGraph Centers
noncomputable section
set_option autoImplicit false
universe u
variable {V : Type u} {G : SimpleGraph V} {J A : Finset V}

def Reserve (G : SimpleGraph V) (J A : Finset V) : Prop :=
  ∃ x ∈ J, ∃ y ∈ J, x ≠ y ∧ G.dist x y ≤ 2 ∧ y ∉ A

private theorem next (L : Linked G J) (sub : A ⊆ J) (ne : A.Nonempty)
    (miss : A ≠ J) (k b : ℕ)
    (ok : b+3*J.card ≤ k+3*A.card ∨
      b+3*J.card ≤ k+3*A.card+1 ∧ Reserve G J A) :
    ∃ x ∈ A, ∃ y ∈ J, y ∉ A ∧
     (b+G.dist x y+3*J.card ≤ k+3*(A.card+1) ∨
      b+G.dist x y+3*J.card ≤ k+3*(A.card+1)+1 ∧
        ∃ z ∈ J, ∃ w ∈ J, z ≠ w ∧ G.dist z w ≤ 2 ∧ w ∉ A ∧ w ≠ y) := by
  obtain ⟨x,hx,y,hy,ny,dist⟩ := L A sub ne miss
  rcases ok with budget|⟨budget,z,hz,w,hw,e,d,nw⟩
  · exact ⟨x,hx,y,hy,ny,.inl (by omega)⟩
  by_cases zA : z ∈ A
  · exact ⟨z,zA,w,hw,nw,.inl (by omega)⟩
  refine ⟨x,hx,y,hy,ny,.inr ⟨by omega,?_⟩⟩
  by_cases eq : w=y
  · subst y
    exact ⟨w,hw,z,hz,e.symm,by rw [G.dist_comm]; exact d,zA,e⟩
  exact ⟨z,hz,w,hw,e,d,nw,eq⟩

private theorem grow {A : Finset V} (conn : G.Connected) (L : Linked G J) (sub : A ⊆ J)
    (ne : A.Nonempty) (k b : ℕ) (h : Dom G (↑A : Set V) 0 b)
    (ok : b+3*J.card ≤ k+3*A.card ∨
      b+3*J.card ≤ k+3*A.card+1 ∧ Reserve G J A) :
    Dom G (↑J : Set V) 0 k := by
  classical
  by_cases done : A = J
  · subst A
    rcases ok with budget|⟨_,_,_,_,hw,_,_,nw⟩
    · exact h.pad (by omega)
    exact (nw hw).elim
  obtain ⟨x,hx,y,hy,ny,H⟩ := next L sub ne done k b ok
  have E : Dom G (↑(insert y A) : Set V) 0 (b+G.dist x y) := by
    have H0 := h.extend (A:={y}) (k:=G.dist x y) conn (by simp) (z:=x) hx
      (by simp [G.dist_comm (u:=y) (v:=x)])
    rw [Finset.coe_insert,Set.insert_eq,Set.union_comm]
    exact H0
  refine grow conn L (Finset.insert_subset hy sub) (Finset.insert_nonempty _ _) k _ E ?_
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

variable [Fintype V] {C : Set V}
theorem spare_card (conn : G.Connected) (L : Linked G J) (ne : J.Nonempty)
    (near : ∀ x ∈ C, ∃ y ∈ J, G.dist x y ≤ 1)
    {h : ℕ} (size : J.card < h) : Dom G C 1 (3*(h-1)) := by
  obtain ⟨x,hx⟩ := ne
  have hp := Finset.card_pos.mpr (show J.Nonempty from ⟨x,hx⟩)
  apply lift_spare (b:=3*(J.card-1)) conn _ near (by omega)
  apply grow (A:={x}) conn L (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty x) _ 0
  · apply Dom.clique; simp
  · exact Or.inl (by rw [Finset.card_singleton]; omega)

theorem spare_two (conn : G.Connected) (L : Linked G J)
    (near : ∀ x ∈ C, ∃ y ∈ J, G.dist x y ≤ 1)
    {x y : V} (hx : x ∈ J) (hy : y ∈ J) (ne : x ≠ y) (d : G.dist x y ≤ 2)
    (more : ∃ z ∈ J, ∃ w ∈ J, z ≠ w ∧ G.dist z w ≤ 2 ∧ w ≠ x ∧ w ≠ y) :
    Dom G C 1 (3*(J.card-1)) := by
  classical
  let A : Finset V := {x,y}
  have sub : A ⊆ J := Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
  have size : A.card = 2 := by simp [A,ne]
  have H := Finset.card_le_card sub
  apply lift_spare (b:=3*J.card-5) conn _ near (by omega)
  apply grow (A:=A) conn L sub (Finset.insert_nonempty x {y}) _ 2
  · have one : Dom G ({x} : Set V) 0 0 := Dom.clique (by simp)
    have h := one.extend (A:={y}) (k:=2) conn (by simp) (z:=x) rfl
      (by simpa only [Set.mem_singleton_iff, forall_eq,G.dist_comm (u:=y) (v:=x)] using d)
    simpa [A,Set.pair_comm y x] using h
  · obtain ⟨z,hz,w,hw,e,dw,wx,wy⟩ := more
    exact .inr ⟨by omega,z,hz,w,hw,e,dw,by simp [A,wx,wy]⟩
end
end Terminals
