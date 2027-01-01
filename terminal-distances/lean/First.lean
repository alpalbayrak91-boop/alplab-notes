import Bags
import Spare
namespace Terminals
open Centers SimpleGraph TerminalLaw
noncomputable section
set_option autoImplicit false
universe u
variable {V : Type u} {G : SimpleGraph V} {J : Finset V} {C : Set V}

/-- A private neighbour belongs to exactly one bag. -/
def Private (G : SimpleGraph V) (J : Finset V) (x a : V) :=
   G.dist a x ≤ 1 ∧ ∀ j ∈ J, G.dist j x ≤ 1 → j=a

theorem single_private {a x : V} (conn : G.Connected)
    (iso : ∀ j ∈ J, G.dist a j ≤ 2 → j=a)
    (dx : G.dist a x ≤ 1) : Private G J x a := by
  refine ⟨dx,?_⟩
  intro j hj d
  apply iso j hj
  have t := conn.dist_triangle (u:=a) (v:=x) (w:=j)
  rw [G.dist_comm (u:=x) (v:=j)] at t
  omega

theorem one_bag [Nontrivial V] (conn : G.Connected) (hc : G.IsVertexCover C)
    (sub : (↑J : Set V) ⊆ C) (free : G.IsIndepSet J)
    (hmax : MaxC G C J) (near : ∀ v ∈ C, ∃ a ∈ J, G.dist v a ≤ 1)
    (ne : J.Nonempty) (no : ∀ y ∈ J, ∀ j ∈ J, G.dist y j ≤ 2 → j=y) :
    Dom G C 1 (3*(J.card-1)) := by
  obtain ⟨a,ha⟩ := ne
  apply add_bags conn hc sub free hmax near (Finset.singleton_subset_iff.mpr ha)
    (Finset.singleton_nonempty a) (fun y hy _ => no y hy)
  rw [Finset.card_singleton]
  apply Dom.clique
  intro x hx y hy
  simp only [bags,Set.mem_ofPred,Finset.mem_singleton,exists_eq_left] at hx hy
  exact Centers.private_clique conn sub free hmax ha hx.1 hy.1 hx.2 hy.2
    (single_private conn (no a ha) hx.2).2 (single_private conn (no a ha) hy.2).2

def paintPair (G : SimpleGraph V) (a b x : V) : Option Bool :=
  if G.dist a x ≤ 1 then (if G.dist b x ≤ 1 then none else some false)
  else some true

variable {a b : V}
theorem pair_color [DecidableEq V] (conn : G.Connected)
    (_ab : a ≠ b) (ha : a ∈ J) (hb : b ∈ J)
    (solo : Singly G J {a,b}) {x : V} (hx : x ∈ bags G C {a,b}) :
    (paintPair G a b x = some false ∧ Private G J x a) ∨
    (paintPair G a b x = some true ∧ Private G J x b) ∨
    (paintPair G a b x = none ∧ G.dist a x ≤ 1 ∧ G.dist b x ≤ 1) := by
  have key (j : V) (hj : j ∈ J) (hd : G.dist j x ≤ 1) : j = a ∨ j = b := by
    obtain ⟨_,i,hi,di⟩ := hx
    by_cases h : j ∈ ({a,b} : Finset V)
    · simpa only [Finset.mem_insert,Finset.mem_singleton] using h
    have ij : G.dist j i ≤ 2 := by
      have t := conn.dist_triangle (u:=j) (v:=x) (w:=i)
      rw [G.dist_comm (u:=x) (v:=i)] at t
      omega
    have ii : i ∈ J := (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hi
    exact (h (solo j hj h i ii ij ▸ hi)).elim
  by_cases ax : G.dist a x ≤ 1
  · by_cases bx : G.dist b x ≤ 1
    · exact .inr (.inr ⟨by simp [paintPair,ax,bx],ax,bx⟩)
    refine .inl ⟨by simp [paintPair,ax,bx],ax,?_⟩
    intro j hj d
    rcases key j hj d with h|rfl
    · exact h
    exact (bx d).elim
  · have bx : G.dist b x ≤ 1 := by
      simp only [bags,Set.mem_ofPred,Finset.mem_insert,Finset.mem_singleton] at hx
      obtain ⟨_,j,h|h,d⟩ := hx
      · exact (ax (h ▸ d)).elim
      exact h ▸ d
    refine .inr (.inl ⟨by simp [paintPair,ax],bx,?_⟩)
    intro j hj d
    rcases key j hj d with rfl|h
    · exact (ax d).elim
    exact h

theorem pair_start [Fintype V] [DecidableEq V] (conn : G.Connected)
    (sub : (↑J : Set V) ⊆ C) (free : G.IsIndepSet J) (hmax : MaxC G C J)
    (ab : a ≠ b) (ha : a ∈ J) (hb : b ∈ J) (dist : G.dist a b ≤ 2)
    (solo : Singly G J {a,b}) :
    Dom G (bags G C {a,b}) 1 3 := by
  let f := paintPair G a b
  let P := Mix.random f 3
  have close {x y i : V} (hx : G.dist i x ≤ 1) (hy : G.dist i y ≤ 1) :
      G.dist x y ≤ 2 := by
    have t := conn.dist_triangle (u:=x) (v:=i) (w:=y)
    rw [G.dist_comm (u:=x) (v:=i)] at t
    omega
  have cross {x y : V} (hx : G.dist a x ≤ 1) (hy : G.dist b y ≤ 1) :
      G.dist x y ≤ 4 := by
    have t := conn.dist_triangle (u:=x) (v:=a) (w:=b)
    have u := conn.dist_triangle (u:=x) (v:=b) (w:=y)
    rw [G.dist_comm (u:=x) (v:=a)] at t
    omega
  have random_bound {x y : V} (free : f x = none) (d : G.dist x y ≤ 2) :
      (G.dist x y : ℝ) ≤ (1 : ℝ) + P.val x y := by
    by_cases e : x=y
    · subst y
      simpa using add_nonneg (show (0:ℝ) ≤ 1 by norm_num) (P.nonneg x x)
    have u : P.val x y + P.val x y = ↑(3:ℕ) := Mix.half_val f 3 free e
    have v : (G.dist x y:ℝ) ≤ 2 := by exact_mod_cast d
    norm_num at u
    linarith
  have fixed_bound {x y : V} (fx : f x = some false) (fy : f y = some true)
      (dx : G.dist a x ≤ 1) (dy : G.dist b y ≤ 1) :
      (G.dist x y : ℝ) ≤ (1:ℝ)+P.val x y := by
    have e : P.val x y = ↑(3:ℕ) := Mix.fixed_val f 3 fx fy (by decide)
    have u : (G.dist x y : ℝ) ≤ 4 := by exact_mod_cast cross dx dy
    rw [e]
    norm_num
    exact_mod_cast u
  refine ⟨P,Mix.random_mass f 3,?_⟩
  intro x hx y hy
  rw [Nat.cast_one]
  rcases pair_color conn ab ha hb solo hx with ⟨fx,px⟩|⟨fx,px⟩|⟨fx,ax,bx⟩ <;>
    rcases pair_color conn ab ha hb solo hy with ⟨fy,py⟩|⟨fy,py⟩|⟨fy,ay,byy⟩
  · apply le_trans _ (le_add_of_nonneg_right (P.nonneg x y))
    exact_mod_cast private_clique conn sub free hmax ha hx.1 hy.1 px.1 py.1 px.2 py.2
  · exact fixed_bound fx fy px.1 py.1
  · rw [G.dist_comm, P.symm]; exact random_bound fy (close ay px.1)
  · rw [G.dist_comm, P.symm]; exact fixed_bound fy fx py.1 px.1
  · apply le_trans _ (le_add_of_nonneg_right (P.nonneg x y))
    exact_mod_cast private_clique conn sub free hmax hb hx.1 hy.1 px.1 py.1 px.2 py.2
  · rw [G.dist_comm, P.symm]; exact random_bound fy (close byy px.1)
  · exact random_bound fx (close ax py.1)
  · exact random_bound fx (close bx py.1)
  · exact random_bound fx (close ax ay)
end
end Terminals
