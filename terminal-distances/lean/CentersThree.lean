import CentersTwo
import Mathlib.Tactic.Linarith

/-! A peak outside a cover spends two units of independence number
near itself. In capacity three the remaining far vertices form a clique. -/
namespace Centers.Cover
open SimpleGraph Centers.Four Finset

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {C : Set V} {u v : V} {q : ℕ}

/-- An independent family in the cover at distance at least three
from an uncovered peak leaves room for two independent neighbors. -/
theorem far_capacity (conn : G.Connected) (hc : G.IsVertexCover C)
    (cap : Capacity G C q) (pu : IsPeak G u) (hu : u ∉ C) :
    Capacity G {x | x ∈ C ∧ 3 ≤ G.dist u x} (q-2) := by
  classical
  intro T hsub hind
  by_cases hn : T.Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp hn]; simp
  obtain ⟨z,hz⟩ := hn
  have hd := (hsub hz).2
  obtain ⟨a,b,ha,hb,hne,hnab⟩ := peak_fork conn pu (show 2 ≤ G.dist u z by omega)
  have hca := (hc ha).resolve_left hu
  have hcb := (hc hb).resolve_left hu
  have hT : Pack G C T := ⟨fun _ hx => (hsub hx).1,hind⟩
  have hfar (y : V) (hy : G.Adj u y) (x : V) (hx : x ∈ T) : 1 < G.dist x y := by
    have hh := (hsub hx).2
    have ht := conn.dist_triangle (u:=u) (v:=y) (w:=x)
    rw [dist_eq_one_iff_adj.mpr hy,dist_comm (u:=y) (v:=x)] at ht
    omega
  obtain ⟨h0,h1⟩ := hT.add_point hca (hfar a ha)
  have h2 (x : V) (hx : x ∈ insert a T) : 1 < G.dist x b := by
    rcases mem_insert.mp hx with rfl | hx'
    · exact conn.one_lt_dist_of_ne_of_not_adj hne hnab
    exact hfar b hb x hx'
  obtain ⟨h3,h4⟩ := h0.add_point hcb h2
  have := cap _ h3.1 h3.2
  omega

theorem three_far_clique (conn : G.Connected) (hc : G.IsVertexCover C)
    (cap : Capacity G C 3) (pu : IsPeak G u) (hu : u ∉ C) :
    G.IsClique {x | x ∈ C ∧ 3 ≤ G.dist u x} := by
  classical
  intro x hx y hy hxy
  by_contra hn
  have hfar := far_capacity conn hc cap pu hu
  let T : Finset V := {x,y}
  have hsub : (↑T : Set V) ⊆ {t | t ∈ C ∧ 3 ≤ G.dist u t} := by
    intro z hz
    simp only [T,mem_coe,mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy
  have hind : G.IsIndepSet T := by
    intro a ha b hb hab hadj
    simp only [T,mem_coe,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hab rfl
    · exact hn hadj
    · exact hn hadj.symm
    · exact hab rfl
  have h := hfar T hsub hind
  rw [show T.card = 2 by simp [T,hxy]] at h
  omega

theorem three_out_out (conn : G.Connected) (hc : G.IsVertexCover C)
    (cap : Capacity G C 3) (pu : IsPeak G u) (pv : IsPeak G v) (hu : u ∉ C) (hv : v ∉ C) :
    G.dist u v ≤ 3 := by
  by_contra hn
  obtain ⟨a,b,ha,hb,hne,hnab⟩ := peak_fork conn pv
    (show 2 ≤ G.dist v u by rw [dist_comm]; omega)
  have hfar (x : V) (hx : G.Adj v x) : x ∈ C ∧ 3 ≤ G.dist u x := by
    have ht := conn.dist_triangle (u:=u) (v:=x) (w:=v)
    rw [dist_eq_one_iff_adj.mpr hx.symm] at ht
    exact ⟨(hc hx).resolve_left hv,by omega⟩
  exact hnab (three_far_clique conn hc cap pu hu (hfar a ha) (hfar b hb) hne)

theorem three_out_in (conn : G.Connected) (hc : G.IsVertexCover C)
    (cap : Capacity G C 3) (pu : IsPeak G u) (hu : u ∉ C) (hv : v ∈ C) :
    G.dist u v ≤ 5 := by
  by_contra hn
  obtain ⟨p,hp⟩ := conn.exists_walk_length_eq_dist u v
  have hstep (i : ℕ) (hl : 3 ≤ i) (hr : i ≤ 4) (hx : p.getVert i ∈ C) : False := by
    have hpos := (path_position p hp (i:=i) (by omega)).1
    have hne : p.getVert i ≠ v := by
      intro he
      rw [he] at hpos
      omega
    have ha := three_far_clique conn hc cap pu hu
      (show p.getVert i ∈ C ∧ 3 ≤ G.dist u (p.getVert i) from ⟨hx,by omega⟩)
      (show v ∈ C ∧ 3 ≤ G.dist u v from ⟨hv,by omega⟩) hne
    have ht := conn.dist_triangle (u:=u) (v:=p.getVert i) (w:=v)
    rw [dist_eq_one_iff_adj.mpr ha] at ht
    omega
  rcases hc (p.adj_getVert_succ (i:=3) (by omega)) with h | h
  · exact hstep 3 (by decide) (by decide) h
  exact hstep 4 (by decide) (by decide) h

/-- Only the far clique contributes above the two-unit baseline. -/
theorem three_cross_sum (conn : G.Connected) (hc : G.IsVertexCover C)
    (cap : Capacity G C 3) (pu : IsPeak G u) (hu : u ∉ C)
    (A : Finset V) (ha : (↑A : Set V) ⊆ C) (f : ℕ)
    (size : ∀ T : Finset V, T ⊆ A → G.IsClique (↑T : Set V) → T.card ≤ f) :
    (∑ y ∈ A, (G.dist u y:ℝ)) ≤ 2*(A.card:ℝ)+3*(f:ℝ) := by
  let F := A.filter (fun y => 3 ≤ G.dist u y)
  have hs : F ⊆ A := filter_subset _ _
  have hf : G.IsClique (↑F : Set V) := by
    intro x hx y hy
    exact three_far_clique conn hc cap pu hu
      (show x ∈ C ∧ 3 ≤ G.dist u x from ⟨ha (hs hx),(mem_filter.mp hx).2⟩)
      (show y ∈ C ∧ 3 ≤ G.dist u y from ⟨ha (hs hy),(mem_filter.mp hy).2⟩)
  have hn := (Nat.cast_le (α:=ℝ)).mpr (size F hs hf)
  calc
    _ ≤ ∑ y ∈ A, ((2:ℝ)+3*(if 3 ≤ G.dist u y then 1 else 0)) := by
      refine sum_le_sum fun y hy => ?_
      split
      · have hh := (Nat.cast_le (α:=ℝ)).mpr (three_out_in conn hc cap pu hu (ha hy))
        norm_num at hh ⊢
        exact hh
      · rename_i h
        have hh : (G.dist u y:ℝ) ≤ 2 := by exact_mod_cast (show G.dist u y ≤ 2 by omega)
        simpa using hh
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,sum_boole]
      unfold F at hn
      linarith

#print axioms far_capacity
#print axioms three_far_clique
#print axioms three_out_out
#print axioms three_out_in
#print axioms three_cross_sum
end Centers.Cover
