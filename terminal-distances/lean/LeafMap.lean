import CentersPeak
import Bags

/-! A light endpoint for the peak assignment. A peak missing all centers
by at least two steps can avoid any prescribed center while still paying
exactly two. Count only the remaining peaks when choosing an endpoint. -/
namespace Centers
open SimpleGraph Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
universe u
variable {V : Type u} {G : SimpleGraph V} {J : Finset V} {C : Set V}
variable [Fintype V] [DecidableRel G.Adj]

/-- A remote peak has a two-step route to a center other than z. -/
theorem peak_avoid (conn : G.Connected) (hc : G.IsVertexCover C)
    (sub : (↑J : Set V) ⊆ C) (ind : G.IsIndepSet J) (mx : Terminals.MaxC G C J)
    (near : ∀ x ∈ C, ∃ y ∈ J, G.dist x y ≤ 1) {z x : V} (hz : z ∈ J)
    (hp : IsPeak G x) (remote : ∀ j ∈ J, 2 ≤ G.dist x j) :
    ∃ j ∈ J, j ≠ z ∧ G.dist x j = 2 := by
  have nc : x ∉ C := by
    intro h
    obtain ⟨j,hj,dj⟩ := near x h
    have := remote j hj
    omega
  obtain ⟨r,s,hr,hs,rs,noEdge⟩ := peak_fork conn hp (remote z hz)
  have cr := (hc hr).resolve_left nc
  have cs := (hc hs).resolve_left nc
  by_contra hn
  have alone {t : V} (e : G.Adj x t) (j : V) (hj : j ∈ J) (d : G.dist j t ≤ 1) :
      j=z := by
    by_contra ne
    have ht := conn.dist_triangle (u:=x) (v:=t) (w:=j)
    rw [dist_eq_one_iff_adj.mpr e,G.dist_comm (u:=t) (v:=j)] at ht
    have := remote j hj
    exact hn ⟨j,hj,ne,by omega⟩
  have reach {t : V} (e : G.Adj x t) (ct : t ∈ C) : G.dist z t ≤ 1 := by
    obtain ⟨j,hj,dj⟩ := near t ct
    rw [G.dist_comm] at dj
    rwa [← alone e j hj dj]
  have low := conn.one_lt_dist_of_ne_of_not_adj rs noEdge
  exact low.not_ge (private_clique conn sub ind mx hz cr cs (reach hr cr) (reach hs cs)
    (alone hr) (alone hs))

variable [DecidableEq V]

/-- The exception set is precisely the set of peaks at distance two
from the nearest center. No exceptional assignment goes to z. -/
theorem leaf_map_precise (conn : G.Connected) (hc : G.IsVertexCover C)
    (sub : (↑J : Set V) ⊆ C) (ind : G.IsIndepSet J) (mx : Terminals.MaxC G C J)
    (near : ∀ x ∈ C, ∃ y ∈ J, G.dist x y ≤ 1)
    (far : ∀ x : V, ∃ y ∈ J, G.dist x y ≤ 2)
    (S : Finset V) (hp : ∀ x ∈ S, IsPeak G x) {a b : V}
    (ha : a ∈ J) (hb : b ∈ J) (ab : a ≠ b) :
    ∃ z ∈ J, (z=a ∨ z=b) ∧ ∃ (p : V → V) (T : Finset V),
      (∀ x, p x ∈ J) ∧ (∀ x ∈ S, G.dist x (p x) ≤ 1 + if x ∈ T then 1 else 0) ∧
      T ⊆ S ∧ 2*(S.filter (fun x => p x=z)).card + T.card ≤ S.card ∧
      (∀ x, x ∈ T ↔ x ∈ S ∧ ∀ j ∈ J, 2 ≤ G.dist x j) ∧
      (∀ x ∈ T, p x ≠ z ∧ G.dist x (p x) = 2) := by
  classical
  let N (x : V) := ∃ j ∈ J, G.dist x j ≤ 1
  let A := S.filter N
  let T := S.filter (fun x => ¬N x)
  have exactT (x : V) : x ∈ T ↔ x ∈ S ∧ ∀ j ∈ J, 2 ≤ G.dist x j := by
    rw [show T = S.filter (fun x => ¬N x) from rfl,mem_filter]
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · intro h j hj
      have : ¬ G.dist x j ≤ 1 := fun d => h ⟨j,hj,d⟩
      omega
    · rintro h ⟨j,hj,d⟩
      have := h j hj
      omega
  have chooseNear (x : V) : ∃ j ∈ J, N x → G.dist x j ≤ 1 := by
    by_cases h : N x
    · obtain ⟨j,hj,d⟩ := h
      exact ⟨j,hj,fun _ => d⟩
    obtain ⟨j,hj,_⟩ := far x
    exact ⟨j,hj,fun t => (h t).elim⟩
  choose f hf df using chooseNear
  let B (z : V) := A.filter (fun x => f x=z)
  have dis : Disjoint (B a) (B b) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    exact ab ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  have bound : (B a).card + (B b).card ≤ A.card := by
    rw [← card_union_of_disjoint dis]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have small : ∃ z ∈ J, (z=a ∨ z=b) ∧ 2*(B z).card ≤ A.card := by
    by_cases h : 2*(B a).card ≤ A.card
    · exact ⟨a,ha,Or.inl rfl,h⟩
    exact ⟨b,hb,Or.inr rfl,by omega⟩
  obtain ⟨z,hz,abz,bz⟩ := small
  have chooseAll (x : V) : ∃ j ∈ J, (x ∈ T → j ≠ z ∧ G.dist x j = 2) ∧
      (x ∉ T → j = f x) := by
    by_cases h : x ∈ T
    · obtain ⟨hs,remote⟩ := (exactT x).mp h
      obtain ⟨j,hj,nj,d⟩ := peak_avoid conn hc sub ind mx near hz (hp x hs) remote
      exact ⟨j,hj,fun _ => ⟨nj,d⟩,fun hn => (hn h).elim⟩
    exact ⟨f x,hf x,fun hh => (h hh).elim,fun _ => rfl⟩
  choose p hJ hT hA using chooseAll
  have localN (x : V) (hs : x ∈ S) (ht : x ∉ T) : N x :=
    Classical.byContradiction fun hn => ht (mem_filter.mpr ⟨hs,hn⟩)
  refine ⟨z,hz,abz,p,T,hJ,?_,filter_subset _ _,?_,exactT,hT⟩
  · intro x hs
    by_cases ht : x ∈ T
    · rw [(hT x ht).2,ite_eq_left ht]
    · rw [hA x ht,ite_eq_right ht]
      exact df x (localN x hs ht)
  · have inclus : S.filter (fun x => p x=z) ⊆ B z := by
      intro x hx
      obtain ⟨hs,eq⟩ := mem_filter.mp hx
      have ht : x ∉ T := fun h => (hT x h).1 eq
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs,localN x hs ht⟩,(hA x ht).symm.trans eq⟩
    have size : A.card + T.card = S.card := card_filter_add_card_filter_not _
    have := card_le_card inclus
    omega

theorem leaf_map [Nontrivial V] (conn : G.Connected) (hc : G.IsVertexCover C)
    (sub : (↑J : Set V) ⊆ C) (ind : G.IsIndepSet J) (mx : Terminals.MaxC G C J)
    (near : ∀ x ∈ C, ∃ y ∈ J, G.dist x y ≤ 1)
    (far : ∀ x : V, ∃ y ∈ J, G.dist x y ≤ 2)
    (S : Finset V) (hp : ∀ x ∈ S, IsPeak G x) {a b : V}
    (ha : a ∈ J) (hb : b ∈ J) (ab : a ≠ b) :
    ∃ z ∈ J, (z=a ∨ z=b) ∧ ∃ (p : V → V) (T : Finset V),
      (∀ x, p x ∈ J) ∧ (∀ x ∈ S, G.dist x (p x) ≤ 1 + if x ∈ T then 1 else 0) ∧
      T ⊆ S ∧ 2*(S.filter (fun x => p x=z)).card + T.card ≤ S.card := by
  obtain ⟨z,hz,abz,p,T,hJ,hm,hs,sz,_⟩ :=
    leaf_map_precise conn hc sub ind mx near far S hp ha hb ab
  exact ⟨z,hz,abz,p,T,hJ,hm,hs,sz⟩

#print axioms peak_avoid
#print axioms leaf_map_precise
#print axioms leaf_map
end
end Centers
