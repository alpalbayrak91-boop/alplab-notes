import Mix

/-! A fair cut with selected positions fixed, and the two operations
    needed to bring the cover estimate back to the original graph. -/
namespace Terminals
open TerminalLaw SimpleGraph
noncomputable section
set_option autoImplicit false
universe u
variable {V : Type u}
variable [Fintype V]
namespace Mix
open scoped Classical
def paint (f : V → Option Bool) (a : V → Bool) (x : V) :=
  (f x).getD (a x)
def random (f : V → Option Bool) (k : ℕ) : Mix V :=
  ⟨V → Bool, inferInstance, fun _ => (k:ℝ) / (Fintype.card (V → Bool) : ℝ),
    fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), paint f⟩
variable (f : V → Option Bool) (k : ℕ) {x y : V}
@[simp] theorem random_mass : (random f k).mass = k := by
  change (∑ _ : V → Bool, (k:ℝ) / (Fintype.card (V → Bool):ℝ)) = _
  have hn : (Fintype.card (V → Bool):ℝ) ≠ 0 :=
    ne_of_gt (by exact_mod_cast Fintype.card_pos (α:=V → Bool))
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_div_cancel₀ _ hn]

theorem fixed_val {i j : Bool} (fx : f x = some i) (fy : f y = some j)
    (ne : i ≠ j) : (random f k).val x y = k := by
  rw [← random_mass f k]
  unfold val mass
  apply Finset.sum_congr rfl
  intro t _
  change _ * sep (paint f t) x y = _
  simp [sep,paint,fx,fy,ne]

theorem half_val (fx : f x = none) (ne : x ≠ y) :
    (random f k).val x y + (random f k).val x y = k := by
  let flip (a : V → Bool) (v : V) := if v=x then !(a x) else a v
  have inv : Function.Involutive flip := by
    intro a
    funext v
    by_cases h : v=x <;> simp [flip,h]
  let swap := inv.toPerm
  let P := random f k
  let F (a : V → Bool) := P.w a * sep (paint f a) x y
  have pair (a : V → Bool) : F a + F (swap a) = P.w a := by
    have hu : paint f (swap a) x = !(a x) := by
      change paint f (flip a) x = _
      simp [paint, flip,fx]
    have hv : paint f (swap a) y = paint f a y := by
      change paint f (flip a) y = _
      simp [paint,flip,ne.symm]
    have ht : paint f a x = a x := by simp [paint,fx]
    have same : P.w (swap a) = P.w a := rfl
    unfold F sep
    rw [hu,hv,ht,same]
    cases a x <;> cases paint f a y <;> simp
  change (∑ a, F a) + (∑ a, F a) = _
  calc
    _ = (∑ a, F a) + (∑ a, F (swap a)) := by rw [Equiv.sum_comp]
    _ = P.mass := by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ => pair a
    _ = _ := random_mass f k
end Mix

omit [Fintype V] in
theorem lift_base {S : Set V} {G : SimpleGraph V} {b : ℕ}
    (conn : G.Connected) (h : Dom G S 1 b)
    (near : ∀ x : V, ∃ y ∈ S, G.dist x y ≤ 1) :
    Dom G Set.univ 3 b := by
  choose f hf hnear using near
  obtain ⟨P,hm,t⟩ := h
  refine ⟨P.pull f,hm,?_⟩
  intro x _ y _
  have u := conn.dist_triangle (u:=x) (v:=f x) (w:=y)
  have v := conn.dist_triangle (u:=f x) (v:=f y) (w:=y)
  have j := hnear y
  rw [dist_comm] at j
  have dist : G.dist x y ≤ 2+G.dist (f x) (f y) := by have := hnear x; omega
  have z : (G.dist x y:ℝ) ≤ 2+G.dist (f x) (f y) := by exact_mod_cast dist
  rw [Mix.pull_val]
  have hw := t (f x) (hf x) (f y) (hf y)
  norm_num at hw ⊢
  linarith

theorem lift_spare {S : Set V} {J : Finset V} {G : SimpleGraph V} {b k : ℕ}
    (conn : G.Connected) (h : Dom G (↑J : Set V) 0 b)
    (near : ∀ x ∈ S, ∃ y ∈ J, G.dist x y ≤ 1)
    (space : b+2 ≤ k) :
    Dom G S 1 k := by
  classical
  have H (x : V) : ∃ y : V, x ∈ S → y ∈ J ∧ G.dist x y ≤ 1 := by
    by_cases c : x ∈ S
    · obtain ⟨y,e,d⟩ := near x c
      exact ⟨y,fun _ => ⟨e,d⟩⟩
    exact ⟨x,fun u => (c u).elim⟩
  choose f hf using H
  obtain ⟨P,hm,t⟩ := h
  apply Dom.pad _ space
  let Q : Mix V := Mix.random (fun _ => none) 2
  refine ⟨(P.pull f).add Q,by simp [Q,hm],?_⟩
  intro x hx y hy
  by_cases ne : x=y
  · subst y
    simpa using (add_nonneg (show (0:ℝ) ≤ (↑(1:ℕ) : ℝ) by norm_num)
       (((P.pull f).add Q).nonneg x x))
  have u := conn.dist_triangle (u:=x) (v:=f x) (w:=y)
  have v := conn.dist_triangle (u:=f x) (v:=f y) (w:=y)
  have j := (hf y hy).2
  rw [dist_comm] at j
  have dist : G.dist x y ≤ 2+G.dist (f x) (f y) := by have := (hf x hx).2; omega
  have z : (G.dist x y:ℝ) ≤ 2+G.dist (f x) (f y) := by exact_mod_cast dist
  have uv : Q.val x y + Q.val x y = ↑(2:ℕ) := Mix.half_val (fun _ => none) 2 rfl ne
  rw [Mix.add_val,Mix.pull_val]
  have hw := t (f x) (hf x hx).1 (f y) (hf y hy).1
  norm_num at hw uv ⊢
  linarith
end
end Terminals
