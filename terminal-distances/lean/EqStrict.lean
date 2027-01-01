import TreeSpare
import Main

/-! Strictness when the center budget has two unused units. The constant
cut has positive probability and zero value under the uniform cut law. -/
namespace Terminals.Tree
open SimpleGraph TerminalLaw Finset
set_option autoImplicit false
universe u v
variable {V : Type u} {G : SimpleGraph V} {I : Type v}

/-- Any upper bound for the cut values is strictly above half of the total
positive demand on distinct pairs. Repeated pairs are permitted. -/
theorem strict_half [Fintype V] (pairs : Finset I) (x y : I → V)
    (w : I → ℝ) (M : ℝ) (hne : ∀ i ∈ pairs, x i ≠ y i)
    (pos : 0 < ∑ i ∈ pairs, w i)
    (bound : ∀ L : V → Bool, ∑ i ∈ pairs, w i * sep L (x i) (y i) ≤ M) :
    (∑ i ∈ pairs, w i) < 2*M := by
  classical
  let q : ℝ := 2 / (Fintype.card (V → Bool) : ℝ)
  let F (L : V → Bool) := ∑ i ∈ pairs, w i * sep L (x i) (y i)
  have hc : 0 < (Fintype.card (V → Bool) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α:= V → Bool)
  have hq : 0 < q := div_pos (by norm_num) hc
  have fair (i : I) (hi : i ∈ pairs) :
      ∑ L : V → Bool, q * sep L (x i) (y i) = 1 := by
    have hh := Mix.half_val (fun _ : V => none) 2 rfl (hne i hi)
    norm_num at hh
    have he : (Mix.random (fun _ : V => none) 2).val (x i) (y i) = 1 := by linarith
    unfold Mix.val at he
    have paint_none (a : V → Bool) : Mix.paint (fun _ => none) a = a := rfl
    simpa [Mix.random, paint_none, q] using! he
  have heq : (∑ i ∈ pairs, w i) = ∑ L : V → Bool, q * F L := by
    calc
      _ = ∑ i ∈ pairs, w i * (∑ L : V → Bool, q * sep L (x i) (y i)) := by
        exact sum_congr rfl fun i hi => by rw [fair i hi, mul_one]
      _ = _ := by
        simp only [F,mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun L _ => sum_congr rfl fun i _ => ?_
        ring
  have htop : (∑ _ : V → Bool, q * M) = 2*M := by
    rw [sum_const, nsmul_eq_mul, card_univ, ← mul_assoc]
    unfold q
    rw [mul_div_cancel₀ _ hc.ne']
  have hle (L : V → Bool) (_ : L ∈ univ) : q * F L ≤ q * M :=
    mul_le_mul_of_nonneg_left (bound L) hq.le
  have hM : 0 < M := by
    have hu := sum_le_sum (s:=univ) hle
    rw [← heq,htop] at hu
    linarith
  rw [heq, ← htop]
  apply sum_lt_sum hle
  refine ⟨fun _ => false,mem_univ _,mul_lt_mul_of_pos_left ?_ hq⟩
  simpa [F,sep] using hM

/-- Two units saved on the centers give a strict bound for arbitrary
nonzero nonnegative demands with distinct endpoints. -/
theorem strict_cheap [Fintype V] (conn : G.Connected) {J : Finset V} {h b : ℕ}
    (far : ∀ v : V, ∃ w ∈ J, G.dist v w ≤ 2)
    (dj : Dom G (↑J : Set V) 0 b) (hs : b+2 ≤ 3*(h-1))
    (pairs : Finset I) (x y : I → V) (w : I → ℝ) (M : ℝ)
    (hw : ∀ i ∈ pairs, 0 ≤ w i) (hne : ∀ i ∈ pairs, x i ≠ y i)
    (pos : 0 < ∑ i ∈ pairs, w i)
    (bound : ∀ L : V → Bool, ∑ i ∈ pairs, w i * sep L (x i) (y i) ≤ M) :
    (∑ i ∈ pairs, w i * (G.dist (x i) (y i) : ℝ)) <
      3*(∑ i ∈ pairs, w i)+3*((h-1:ℕ):ℝ)*M := by
  classical
  choose f hf hd using far
  have lift : Dom G Set.univ 4 b := by
    obtain ⟨P,hm,hu⟩ := dj
    refine ⟨P.pull f,hm,?_⟩
    intro a _ c _
    have h1 := conn.dist_triangle (u:=a) (v:=f a) (w:=c)
    have h2 := conn.dist_triangle (u:=f a) (v:=f c) (w:=c)
    have h3 := hd c
    rw [G.dist_comm] at h3
    have h4 := hd a
    have hdist : (G.dist a c : ℝ) ≤ 4 + G.dist (f a) (f c) := by
      exact_mod_cast (show G.dist a c ≤ 4 + G.dist (f a) (f c) by omega)
    have hz := hu (f a) (hf a) (f c) (hf c)
    rw [Mix.pull_val]
    norm_num at hz ⊢
    linarith
  have hhalf := strict_half pairs x y w M hne pos bound
  have hM : 0 ≤ M := by linarith
  have hb : (b:ℝ)+2 ≤ 3*((h-1:ℕ):ℝ) := by exact_mod_cast hs
  have hm := mul_le_mul_of_nonneg_right hb hM
  have hu := lift.linear pairs x y w hw bound
  norm_num at hu
  linarith

#print axioms strict_half
#print axioms strict_cheap
end Terminals.Tree
