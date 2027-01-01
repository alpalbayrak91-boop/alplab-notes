import LeafMap

/-! For two removable centers, remote peaks avoid the first center.
Those assigned to the second can also use the first. -/
namespace Centers
open SimpleGraph Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
universe u
variable {V : Type u} {G : SimpleGraph V} {J : Finset V} {C : Set V}
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

theorem double_map [Nontrivial V] (conn : G.Connected) (hc : G.IsVertexCover C)
    (sub : (↑J : Set V) ⊆ C) (ind : G.IsIndepSet J) (mx : Terminals.MaxC G C J)
    (near : ∀ x ∈ C, ∃ y ∈ J, G.dist x y ≤ 1)
    (far : ∀ x : V, ∃ y ∈ J, G.dist x y ≤ 2)
    (S : Finset V) (hp : ∀ x ∈ S, IsPeak G x) {a b : V}
    (ha : a ∈ J) (hb : b ∈ J) (ab : a ≠ b) :
    ∃ (p : V → V) (T U : Finset V), (∀ x, p x ∈ J) ∧
      (∀ x ∈ S, G.dist x (p x) ≤ 1 + if x ∈ T then 1 else 0) ∧
      T ⊆ S ∧ U ⊆ T ∧ (∀ x ∈ U, p x=b ∧ G.dist x a ≤ 2) ∧
      (∀ x ∈ T, p x ≠ a ∧ (p x=b → x ∈ U)) := by
  classical
  obtain ⟨_,_,_,f,T,hf,df,ts,_,exactT,_⟩ :=
    leaf_map_precise conn hc sub ind mx near far S hp ha hb ab
  have choice (x : V) : ∃ j ∈ J, (x ∉ T → j=f x) ∧
      (x ∈ T → j ≠ a ∧ G.dist x j = 2 ∧ (j=b → G.dist x a ≤ 2)) := by
    by_cases h : x ∈ T
    · obtain ⟨hs,remote⟩ := (exactT x).mp h
      by_cases da : G.dist x a ≤ 2
      · obtain ⟨j,hj,ja,d⟩ := peak_avoid conn hc sub ind mx near ha (hp x hs) remote
        exact ⟨j,hj,fun hn => (hn h).elim,fun _ => ⟨ja,d,fun _ => da⟩⟩
      obtain ⟨j,hj,jb,d⟩ := peak_avoid conn hc sub ind mx near hb (hp x hs) remote
      have ja : j ≠ a := by
        intro e
        rw [e] at d
        exact da d.le
      exact ⟨j,hj,fun hn => (hn h).elim,fun _ => ⟨ja,d,fun e => (jb e).elim⟩⟩
    exact ⟨f x,hf x,fun _ => rfl,fun ht => (h ht).elim⟩
  choose p hJ localP remoteP using choice
  refine ⟨p,T,T.filter (fun x => p x=b),hJ,?_,ts,filter_subset _ _,?_,?_⟩
  · intro x hs
    by_cases h : x ∈ T
    · rw [(remoteP x h).2.1,ite_eq_left h]
    rw [localP x h]
    exact df x hs
  · intro x hx
    obtain ⟨ht,e⟩ := mem_filter.mp hx
    exact ⟨e,(remoteP x ht).2.2 e⟩
  · intro x ht
    exact ⟨(remoteP x ht).1,fun e => mem_filter.mpr ⟨ht,e⟩⟩

#print axioms double_map
end
end Centers
