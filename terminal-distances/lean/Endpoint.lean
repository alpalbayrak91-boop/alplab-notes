import LeafCost
/-! Average-distance correction for the intersection of the terminals
    with any maximum independent set. -/
namespace Terminals
open Centers SimpleGraph TerminalLaw Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {V : Type*} [Finite V] [Nontrivial V] {G : SimpleGraph V}
variable {S I : Finset V}

theorem intersection_bound [DecidableEq V] (conn : G.Connected)
    (hi : G.IsIndepSet I) (hsize : I.card = G.indepNum) (hk : 2 ≤ S.card) :
    terminalAverage G S ≤ 1 + 2*((S ∩ I).card:ℝ)/S.card +
     3*((bipartiteOrder G - G.indepNum-1 : ℕ):ℝ)*balancedFactor S.card := by
  classical
  let C := (↑I : Set V)ᶜ
  have hc : G.IsVertexCover C := isVertexCover_compl.mpr hi
  let m := (G.induce C).indepNum-1
  obtain ⟨P,hm,hu⟩ := corrected conn hc
  let r (x : V) : ℝ := if x ∈ I then 1 else 0
  have rs : (∑ x ∈ S, r x) = ((S ∩ I).card:ℝ) := by simp [r]
  have up (x y : V) : (G.dist x y:ℝ) ≤ 1+(r x+r y)+3*(m:ℝ)*P.val x y := by
    have H := hu x y
    by_cases xi : x ∈ I <;> by_cases yi : y ∈ I <;>
      simp [r,m,C,xi,yi] at H ⊢ <;> linarith
  have H := sum_le_sum (s:=S.offDiag) (fun e _ => up e.1 e.2)
  rw [sum_offDiag_eq S (fun x y => (G.dist x y:ℝ)) (by simp),sum_add_distrib,
    sum_add_distrib,mark_count,rs,←mul_sum,sum_const,nsmul_eq_mul,card_offDiag_real] at H
  have U := P.sum_offDiag_le S
  rw [hm,one_mul] at U
  have lb : (m:ℝ) ≤ ((bipartiteOrder G - G.indepNum-1 : ℕ):ℝ) := by
    exact_mod_cast Nat.sub_le_sub_right (induced_compl_le_gap hi hsize) 1
  have bound := mul_le_mul (mul_le_mul_of_nonneg_left lb (by norm_num : (0:ℝ) ≤ 3)) U
    (sum_nonneg fun e _ => P.nonneg _ _) (by positivity)
  have low : (2:ℝ) ≤ S.card := by exact_mod_cast hk
  have pos : (0:ℝ) < S.card := by linarith
  have den := mul_pos pos (show (0:ℝ) < (S.card:ℝ)-1 by linarith)
  unfold terminalAverage balancedFactor
  rw [div_le_iff₀ den, add_mul, mul_assoc (3*_), div_mul_cancel₀ _ den.ne',
    add_mul, ← mul_assoc (2*_ / _), div_mul_cancel₀ _ pos.ne']
  linarith only [bound,H]
#print axioms intersection_bound
end
end Terminals
