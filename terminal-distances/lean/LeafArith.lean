import CentersTwoMean

/-! The leaf estimate for the mean distance of marked peaks.
All distances here are summed over ordered distinct pairs. -/

namespace Centers

/-- The gap consists of a parity correction, a square, and the unused
part of the capacity 2c+t ≤ k. This identity retains each source of slack. -/
theorem leaf_identity (k c t m : ℕ) (hm : 1 ≤ m) :
    (8:ℝ)/3*((k:ℝ)*(k-1)) + 3*(m:ℝ)*(2*((k^2/4:ℕ):ℝ)) -
      (2*((k:ℝ)*(k-1)) + 2*t*((k:ℝ)-1) +
        3*((m-1:ℕ):ℝ)*(2*((k^2/4:ℕ):ℝ)) + 6*c*((k:ℝ)-c)) =
      (2*((k:ℝ)-1)/3 - 3*((k%2:ℕ):ℝ)/2) +
      (3*((k:ℝ)-2*c)-2*((k:ℝ)-1))^2/6 + 2*((k:ℝ)-1)*(k-2*c-t:ℝ) := by
  rw [Nat.cast_sub hm,Nat.cast_one]
  linarith only [Cover.square_div_four k]

/-- At every k ≥ 4, even odd-order rounding leaves at least one half
unit of slack in the ordered sum. -/
theorem leaf_slack (k c t m : ℕ) (hk : 4 ≤ k) (hm : 1 ≤ m) (small : 2*c+t ≤ k)
    (D : ℝ) (hd : D ≤ 2*((k:ℝ)*(k-1)) + 2*t*((k:ℝ)-1) +
      3*((m-1:ℕ):ℝ)*(2*((k^2/4:ℕ):ℝ)) + 6*c*((k:ℝ)-c)) :
    D + 1/2 ≤ (8:ℝ)/3*((k:ℝ)*(k-1)) + 3*(m:ℝ)*(2*((k^2/4:ℕ):ℝ)) := by
  have n : (4:ℝ) ≤ k := by exact_mod_cast hk
  have s : 2*(c:ℝ)+t ≤ k := by exact_mod_cast small
  have p : ((k%2:ℕ):ℝ) ≤ 1 := by exact_mod_cast (show k%2 ≤ 1 by omega)
  have r := mul_nonneg (show (0:ℝ) ≤ k-1 by linarith)
    (show (0:ℝ) ≤ k-2*c-t by linarith)
  have q := sq_nonneg (3*((k:ℝ)-2*c)-2*((k:ℝ)-1))
  linarith only [leaf_identity k c t m hm,hd,n,p,r,q]

theorem leaf_arith (k c t m : ℕ) (hk : 4 ≤ k) (hm : 1 ≤ m) (small : 2*c+t ≤ k)
    (D : ℝ) (hd : D ≤ 2*((k:ℝ)*(k-1)) + 2*t*((k:ℝ)-1) +
      3*((m-1:ℕ):ℝ)*(2*((k^2/4:ℕ):ℝ)) + 6*c*((k:ℝ)-c)) :
    D/((k:ℝ)*(k-1)) ≤ 8/3 + 3*(m:ℝ)*Terminals.balancedFactor k := by
  have n : (4:ℝ) ≤ k := by exact_mod_cast hk
  have p : (0:ℝ) < (k:ℝ)*(k-1) := mul_pos (by linarith) (by linarith)
  unfold Terminals.balancedFactor
  rw [div_le_iff₀ p,add_mul,mul_assoc (3*(m:ℝ)),div_mul_cancel₀ _ p.ne']
  linarith only [leaf_slack k c t m hk hm small D hd]

#print axioms leaf_identity
#print axioms leaf_slack
#print axioms leaf_arith

end Centers
