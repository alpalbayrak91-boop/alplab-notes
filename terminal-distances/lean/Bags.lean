import Centers
import Fair
namespace Terminals
open Centers SimpleGraph TerminalLaw
noncomputable section
set_option autoImplicit false
universe u
variable {V : Type u} {G : SimpleGraph V} {J A : Finset V} {C : Set V}

/-- One step suffices to move from every point to the cover.
    On an edge at least one endpoint stays in place. -/
theorem retract [Nontrivial V] (conn : G.Connected) (hc : G.IsVertexCover C) :
    ∃ f : V → V, (∀ x, f x ∈ C) ∧ (∀ x ∈ C, f x = x) ∧
       (∀ x, G.dist x (f x) ≤ 1) ∧
       ∀ x y, G.Adj x y → G.dist (f x) (f y) ≤ 2 := by
  classical
  have H (x : V) : ∃ z ∈ C, (x ∈ C → z=x) ∧ G.dist x z ≤ 1 := by
    by_cases h : x ∈ C
    · exact ⟨x,h,fun _ => rfl,by simp⟩
    obtain ⟨u,hu⟩ := Centers.exists_neighbor conn x
    exact ⟨u,(hc hu).resolve_left h,fun c => (h c).elim,
           (SimpleGraph.dist_eq_one_iff_adj.mpr hu).le⟩
  choose f H1 H2 using H
  refine ⟨f,H1,fun x => (H2 x).1,fun x => (H2 x).2,?_⟩
  intro x y e
  have step := conn.dist_triangle (u:=f x) (v:=x) (w:=f y)
  have ex := (H2 x).2
  have ey := (H2 y).2
  rw [G.dist_comm (u:=f x) (v:=x)] at step
  have d := SimpleGraph.dist_eq_one_iff_adj.mpr e
  rcases hc e with u|u
  · rw [(H2 x).1 u]
    have := conn.dist_triangle (u:=x) (v:=y) (w:=f y)
    omega
  · rw [(H2 y).1 u] at step ⊢
    omega

theorem crossing [Nontrivial V] (conn : G.Connected) (hc : G.IsVertexCover C)
    (S : Set V) {a b : V} (ha : a ∈ C) (ha' : a ∈ S) (hb : b ∈ C) (hb' : b ∉ S) :
    ∃ x ∈ S, ∃ y ∈ C, y ∉ S ∧ G.dist x y ≤ 2 := by
  obtain ⟨f,fc,ff,_,fd⟩ := retract conn hc
  by_contra hn
  have prop {u v : V} (adj : G.Adj u v) (hu : f u ∈ S) : f v ∈ S :=
    Classical.byContradiction fun nv => hn ⟨f u,hu,f v,fc v,nv,fd u v adj⟩
  have along {u v : V} (w : G.Walk u v) (hu : f u ∈ S) : f v ∈ S := by
    induction w with
    | nil => exact hu
    | cons adj _ ih => exact ih (prop adj hu)
  obtain ⟨p,_⟩ := conn.exists_walk_length_eq_dist a b
  exact hb' (by simpa only [ff b hb] using along p (by rw [ff a ha];exact ha'))

def bags (G : SimpleGraph V) (C : Set V) (A : Finset V) : Set V :=
   {v | v ∈ C ∧ ∃ a ∈ A, G.dist a v ≤ 1}

def MaxC (G : SimpleGraph V) (C : Set V) (J : Finset V) :=
   ∀ T : Finset V, (↑T : Set V) ⊆ C → G.IsIndepSet T → T.card ≤ J.card

/-- All exceptional centers have already been absorbed into the starting set.
    No unvisited center has a second center at distance at most two. -/
def Singly (G : SimpleGraph V) (J A : Finset V) :=
  ∀ y ∈ J, y ∉ A → ∀ j ∈ J, G.dist y j ≤ 2 → j=y

theorem add_bags [Nontrivial V] (conn : G.Connected) (hc : G.IsVertexCover C)
    (sub : (↑J : Set V) ⊆ C) (free : G.IsIndepSet J)
    (hmax : MaxC G C J) (near : ∀ v ∈ C, ∃ a ∈ J, G.dist v a ≤ 1)
    {A : Finset V} (small : A ⊆ J) (ne : A.Nonempty)
    (single : Singly G J A) (base : Dom G (bags G C A) 1 (3*(A.card-1))) :
    Dom G C 1 (3*(J.card-1)) := by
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
  have enlarge : Dom G (bags G C (insert j A)) 1 (3*((insert j A).card-1)) := by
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
    rw [e,Finset.card_insert_of_notMem nj,show 3*(A.card+1-1) = 3*(A.card-1)+3 by omega]
    apply base.extend conn clique hu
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
end
end Terminals
