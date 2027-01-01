import Tree
import Bags
import Spare
namespace Terminals.Tree
open Centers SimpleGraph TerminalLaw
noncomputable section
set_option autoImplicit false
universe u
variable {V : Type u} {G : SimpleGraph V} {J : Finset V} {C : Set V}

theorem add_bags [Nontrivial V] (conn : G.Connected) (hc : G.IsVertexCover C)
    (sub : (↑J : Set V) ⊆ C) (free : G.IsIndepSet J)
    (hmax : MaxC G C J) (near : ∀ v ∈ C, ∃ a ∈ J, G.dist v a ≤ 1)
    {A : Finset V} (small : A ⊆ J) (ne : A.Nonempty)
    (single : Singly G J A) (base : Cert G (bags G C A) 1 2 (3*(A.card-1)) (A.card-1)) :
    Cert G C 1 2 (3*(J.card-1)) (J.card-1) := by
  classical
  by_cases done : A = J
  · subst A
    have e : bags G C J = C := by
      ext v
      constructor
      · exact fun h => h.1
      intro c
      obtain ⟨j,hj,h⟩ := near v c
      exact ⟨c,j,hj,by rwa [G.dist_comm]⟩
    rw [e] at base
    exact base
  obtain ⟨a,ha⟩ := ne
  have ex : ∃ b ∈ J, b ∉ A := by
    by_contra hh
    exact done (Finset.Subset.antisymm small (fun x hx =>
      Classical.byContradiction fun h => hh ⟨x,hx,h⟩))
  obtain ⟨b,hb,nb⟩ := ex
  have out : b ∉ bags G C A := by
    rintro ⟨_,x,hx,e⟩
    have dx : G.dist b x ≤ 2 := by rw [G.dist_comm];omega
    exact nb (single b hb nb x (small hx) dx ▸ hx)
  obtain ⟨u,hu,v,hv,nv,d⟩ :=
    crossing conn hc (bags G C A) (sub (small ha)) (show a ∈ bags G C A from ⟨sub (small ha),a,ha,by simp⟩)
       (sub hb) out
  obtain ⟨j,hj,dj⟩ := near v hv
  rw [G.dist_comm] at dj
  have nj : j ∉ A := fun h => nv ⟨hv,j,h,dj⟩
  let T := {w | w ∈ C ∧ G.dist j w ≤ 1}
  have alone (w : V) (hw : w ∈ T) (k : V) (hk : k ∈ J) (d0 : G.dist k w ≤ 1) : k=j := by
    apply single j hj nj k hk
    have t := conn.dist_triangle (u:=j) (v:=w) (w:=k)
    rw [G.dist_comm (u:=w) (v:=k)] at t
    have := hw.2
    omega
  have clique (x : V) (hx : x ∈ T) (y : V) (hy : y ∈ T) : G.dist x y ≤ 1 :=
    Centers.private_clique conn sub free hmax hj hx.1 hy.1 hx.2 hy.2 (alone x hx) (alone y hy)
  have enlarge : Cert G (bags G C (insert j A)) 1 2 (3*((insert j A).card-1)) ((insert j A).card-1) := by
    have e : bags G C (insert j A) = bags G C A ∪ T := by
      ext w
      simp only [bags, Set.mem_ofPred,Finset.mem_insert,Set.mem_union,T]
      constructor
      · rintro ⟨hw,k,he,dd⟩
        rcases he with rfl|u
        · exact .inr ⟨hw,dd⟩
        · exact .inl ⟨hw,k,u,dd⟩
      rintro (⟨hw,k,hk,d0⟩|⟨hw,d0⟩)
      · exact ⟨hw,k,.inr hk,d0⟩
      · exact ⟨hw,j,.inl rfl,d0⟩
    have pos : 0 < A.card := Finset.card_pos.mpr ⟨a,ha⟩
    rw [e,Finset.card_insert_of_notMem nj,show 3*(A.card+1-1) = 3*(A.card-1)+3 by omega,
      show A.card+1-1 = A.card-1+1 by omega]
    apply base.extend conn (by decide) le_rfl (by decide) clique hu
    intro w hw
    have dd := conn.dist_triangle (u:=w) (v:=v) (w:=u)
    have h1 := clique w hw v ⟨hv,dj⟩
    rw [G.dist_comm (u:=v) (v:=u)] at dd
    omega
  refine add_bags conn hc sub free hmax near (Finset.insert_subset hj small)
    (Finset.insert_nonempty j A) ?_ enlarge
  intro y hy nA
  exact single y hy (fun h => nA (Finset.mem_insert_of_mem h))
termination_by J.card-A.card
decreasing_by
  classical
  rw [Finset.card_insert_of_notMem nj]
  have lt := Finset.card_lt_card (show A ⊂ J from ⟨small,fun h => done (Finset.Subset.antisymm small h)⟩)
  omega
theorem one_bag [Nontrivial V] (conn : G.Connected) (hc : G.IsVertexCover C)
    (sub : (↑J : Set V) ⊆ C) (free : G.IsIndepSet J)
    (hmax : MaxC G C J) (near : ∀ v ∈ C, ∃ a ∈ J, G.dist v a ≤ 1)
    (ne : J.Nonempty) (no : ∀ y ∈ J, ∀ j ∈ J, G.dist y j ≤ 2 → j=y) :
    Cert G C 1 2 (3*(J.card-1)) (J.card-1) := by
  obtain ⟨a,ha⟩ := ne
  apply add_bags conn hc sub free hmax near (Finset.singleton_subset_iff.mpr ha)
    (Finset.singleton_nonempty a) (fun y hy _ => no y hy)
  rw [Finset.card_singleton]
  apply Cert.relax (u:=1) _ (by decide)
  apply Cert.start
  intro x hx y hy
  simp only [bags,Set.mem_ofPred,Finset.mem_singleton,exists_eq_left] at hx hy
  exact Centers.private_clique conn sub free hmax ha hx.1 hy.1 hx.2 hy.2
    (single_private conn (no a ha) hx.2).2 (single_private conn (no a ha) hy.2).2

end
end Terminals.Tree
