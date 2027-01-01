import EqBase
namespace Terminals.Tight
open SimpleGraph TerminalLaw Finset Stability STBudget Centers
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
universe u
variable {V : Type u} {G : SimpleGraph V} {J : Finset V} {C : Set V} {a b : V}

/-- The specific random law used by Terminals.pair_start, before forgetting
    the identity of its support. -/
private theorem pair_law [Fintype V] [DecidableEq V] (conn : G.Connected)
    (sub : (↑J : Set V) ⊆ C) (free : G.IsIndepSet J) (hmax : MaxC G C J)
    (ab : a ≠ b) (ha : a ∈ J) (hb : b ∈ J) (dist : G.dist a b ≤ 2)
    (solo : Singly G J {a,b}) :
    ∀ x ∈ bags G C {a,b}, ∀ y ∈ bags G C {a,b}, (G.dist x y : ℝ) ≤
     1+(Mix.random (paintPair G a b) 3).val x y := by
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
  intro x hx y hy
  change (G.dist x y : ℝ) ≤ 1 + P.val x y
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


lemma paint_split [Fintype V] (f : V → Option Bool) (x y : V) :
    (Mix.random f 3).val x y = 3*sep (Mix.paint f (fun _ => false)) x y ∨
    ∃ n : ℕ, (Mix.random f 3).val x y = n+3/2 := by
  by_cases e : x=y
  · subst y;left;simp [Mix.val,sep]
  cases hx : f x with
  | none =>
    right;refine ⟨0,?_⟩
    have := Mix.half_val f 3 hx e
    norm_num at this ⊢
    linarith
  | some i =>
    cases hy : f y with
    | none =>
      right;refine ⟨0,?_⟩
      rw [Mix.symm]
      have := Mix.half_val f 3 hy (Ne.symm e)
      norm_num at this ⊢
      linarith
    | some j =>
      left
      by_cases ne : i=j
      · subst j
        simp [Mix.val,Mix.random,sep,Mix.paint,hx,hy]
      rw [Mix.fixed_val f 3 hx hy ne]
      simp [sep,Mix.paint,hx,hy,ne]
theorem pair_start [Fintype V] [DecidableEq V] (conn : G.Connected)
    (sub : (↑J : Set V) ⊆ C) (free : G.IsIndepSet J) (hmax : MaxC G C J)
    (ab : a ≠ b) (ha : a ∈ J) (hb : b ∈ J) (dist : G.dist a b ≤ 2)
    (solo : Singly G J {a,b}) :
    Record G (bags G C {a,b}) 1 := by
  intro S p hp
  let f := paintPair G a b
  let c := fun x => Mix.paint f (fun _ => false) (p x)
  refine ⟨[c],(Mix.random f 3).pull p,rfl,?_,?_,by simp,?_⟩
  · intro j hj l hl
    rw [List.mem_singleton.mp hj,List.mem_singleton.mp hl]
    exact ⟨false,false,fun _ _ h => h⟩
  · intro g hg x y h
    rw [List.mem_singleton.mp hg]
    simp [c,h]
  · intro x y
    refine ⟨pair_law conn sub free hmax ab ha hb dist solo _ (hp _) _ (hp _),?_⟩
    rw [Mix.pull_val]
    simpa [steps,c,sep] using paint_split f (p x) (p y)
end
end Terminals.Tight
