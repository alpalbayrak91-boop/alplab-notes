import CentersTwoMean
/-! Distance sums on a cover with a heavy terminal clique. -/
namespace Centers.Cover
open SimpleGraph Centers.Four Terminals TerminalLaw Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {V : Type*} {G : SimpleGraph V} {A F : Finset V} {C : Set V}

lemma cut_heavy (x y a b : ℝ) (xa : a ≤ x) (yb : b ≤ y)
    (pa : 0 ≤ a) (pb : 0 ≤ b) (big : x+y ≤ 2*(a+b)) :
    2*x*y-2*a*b ≤ 2*(a+b)*(x+y-(a+b)) := by
  rcases le_total (x-a) (y-b) with h|h
  · have H : y-b ≤ a+b := by linarith
    nlinarith only [mul_le_mul_of_nonneg_right H (sub_nonneg.mpr xa),
      mul_le_mul_of_nonneg_left h pb]
  · have H : x-a ≤ a+b := by linarith
    nlinarith only [mul_le_mul_of_nonneg_right H (sub_nonneg.mpr yb),
      mul_le_mul_of_nonneg_left h pa]

lemma sub_diag (sub : F ⊆ A) : F.offDiag ⊆ A.offDiag := by
  intro i hi
  obtain ⟨x,y,e⟩ := mem_offDiag.mp hi
  exact mem_offDiag.mpr ⟨sub x,sub y,e⟩

lemma heavy_cut [DecidableEq V] (sub : F ⊆ A) (big : A.card ≤ 2*F.card) (c : V → Bool) :
    (∑ e ∈ A.offDiag \ F.offDiag, sep c e.1 e.2) ≤ 2*F.card*((A.card:ℝ)-F.card) := by
  have E := sum_sdiff (sub_diag sub) (f:=fun i => sep c i.1 i.2)
  rw [eq_sub_iff_add_eq.mpr E, sum_offDiag_eq A (sep c) (by intro x;simp [sep]),
    sum_offDiag_eq F (sep c) (by intro x;simp [sep]),sep_sum_eq,sep_sum_eq]
  have h (p : V → Prop) [DecidablePred p] :
      ((F.filter p).card:ℝ) ≤ (A.filter p).card := by
    exact_mod_cast card_le_card (filter_subset_filter p sub)
  have size (S : Finset V) :
      ((S.filter (fun x => c x = true)).card:ℝ) +
      ((S.filter (fun x => ¬c x = true)).card:ℝ) = S.card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=S) (fun x => c x=true)
  have Q := cut_heavy _ _ _ _ (h (fun x => c x=true)) (h (fun x => ¬c x=true))
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by rw [size A,size F];exact_mod_cast big)
  rw [size A,size F] at Q
  exact Q

lemma constant_upper (G : SimpleGraph V) (F : Finset V) (r : ℝ)
    (near : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → (G.dist x y:ℝ) ≤ r) :
    (∑ e ∈ F.offDiag, (G.dist e.1 e.2:ℝ)) ≤ r*(F.offDiag.card:ℝ) := by
  calc
    _ ≤ ∑ _e ∈ F.offDiag, r := by
      apply sum_le_sum
      intro i hi
      obtain ⟨x,y,e⟩ := mem_offDiag.mp hi
      exact near _ x _ y e
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

lemma heavy [DecidableEq V] {b : ℕ} (d : Dom G C 1 b)
    (ha : (↑A : Set V) ⊆ C) (sub : F ⊆ A) (clique : G.IsClique (↑F : Set V))
    (big : A.card ≤ 2*F.card) :
    (∑ x ∈ A, ∑ y ∈ A, (G.dist x y:ℝ)) ≤
      (A.card:ℝ)*(A.card-1)+b*(2*F.card*((A.card:ℝ)-F.card)) := by
  obtain ⟨P,hm,hu⟩ := d.normalize
  let R := A.offDiag \ F.offDiag
  have cut (c : V → Bool) : (∑ e ∈ R, (1:ℝ)*sep c e.1 e.2) ≤
      2*F.card*((A.card:ℝ)-F.card) := by simpa [R] using heavy_cut sub big c
  have H := weighted R univ Prod.fst Prod.snd (fun _ => 1)
    (fun e => (G.dist e.1 e.2:ℝ)) P.bit P.w 1 b _
    (by intros;norm_num) (fun j _ => P.pos j) hm (Nat.cast_nonneg _) cut
    (by
      intro i hi
      obtain ⟨x,y,_⟩ := mem_offDiag.mp (mem_sdiff.mp hi).1
      simpa only [Nat.cast_one,Mix.val] using hu _ (ha x) _ (ha y))
  simp only [one_mul,sum_const,nsmul_eq_mul,mul_one] at H
  have K := constant_upper G F 1 (by
    intro x hx y hy xy
    exact_mod_cast (SimpleGraph.dist_eq_one_iff_adj.mpr (clique (show x ∈ (↑F : Set V) from hx)
      (show y ∈ (↑F : Set V) from hy) xy)).le)
  have N : (R.card:ℝ)+(F.offDiag.card:ℝ) = (A.card:ℝ)*(A.card-1) := by
    rw [←card_offDiag_real]
    exact_mod_cast (show R.card + F.offDiag.card = A.offDiag.card by
      rw [show R = A.offDiag \ F.offDiag by rfl,card_sdiff_of_subset (sub_diag sub)]
      exact Nat.sub_add_cancel (card_le_card (sub_diag sub)))
  have E := sum_sdiff (sub_diag sub) (f:=fun i => (G.dist i.1 i.2:ℝ))
  rw [←sum_offDiag_eq A (fun x y => (G.dist x y:ℝ)) (by simp),← E]
  unfold R at H N
  linarith only [N,H,K]
#print axioms heavy
end
end Centers.Cover
