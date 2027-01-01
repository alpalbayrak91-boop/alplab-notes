import LeafArith

/-! Two terminal cuts give an additive 5/2. Their cost is controlled
by a single split according to d = u+v. No upper bound on s is needed
for the algebraic estimate. All distances are summed over ordered pairs.
-/

namespace Centers
set_option autoImplicit false

/-- The contribution left after correcting for the two cuts. Here the
parity r is the remainder of k modulo two. -/
noncomputable def doubleGap (k u v t s r : ℝ) : ℝ :=
  k*(k-1)/2 - 2*t*(k-1) + 3*(k^2-r) -
    6 * (u*(k-u) + (v+s)*(k-v-s) - 2*u*s)

/-- When 2d ≤ k, use the capacity t ≤ k−d directly. The second
cut can contribute at most one quarter-square at its optimum. -/
theorem double_small {k u v t s r : ℝ} (hk : 4 ≤ k)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (small : u+v+t ≤ k)
    (lo : 2*(u+v) ≤ k) (parity : r ≤ 1) :
    3 ≤ doubleGap k u v t s r := by
  let d := u+v
  have dn : 0 ≤ d := add_nonneg hu hv
  have cmp : 0 ≤ 2*k-2-3*d := by unfold d; linarith
  have spare : 0 ≤ k-d-t := by unfold d; linarith
  have identity : doubleGap k u v t s r =
      3*k/2 - 3*r + d*(2*k-2-3*d) + 2*(k-1)*(k-d-t) +
      (3/2)*(k-2*(d+s))^2 + 3*(u-v)^2 := by
    unfold doubleGap d
    ring
  have extra := mul_nonneg (show 0 ≤ k-1 by linarith) spare
  linarith only [identity,hk,parity,mul_nonneg dn cmp,extra,
    sq_nonneg (k-2*(d+s)),sq_nonneg (u-v)]

/-- For 2d ≥ k the contribution of every s ≥ 0 is bounded by the
value at zero. Completing the square in t leaves a parity correction. -/
theorem double_large {k u v t s r : ℝ} (ht : 0 ≤ t)
    (hs : 0 ≤ s) (small : u+v+t ≤ k) (hi : k ≤ 2*(u+v)) :
    (k-1)*(k+2)/6 - 3*r + (3*t-k+1)^2/3 ≤ doubleGap k u v t s r := by
  let d := u+v
  have spare : 0 ≤ k-d-t := by unfold d; linarith
  have sum : 0 ≤ k-d+t := by linarith
  have pay : 0 ≤ 2*d-k+s := by unfold d; linarith
  have identity : doubleGap k u v t s r =
      (k-1)*(k+2)/6 - 3*r + (3*t-k+1)^2/3 +
      3*(k-d-t)*(k-d+t) + 3*(u-v)^2 + 6*s*(2*d-k+s) := by
    unfold doubleGap d
    ring
  linarith only [identity,mul_nonneg spare sum,sq_nonneg (u-v),mul_nonneg hs pay]

/-- At width five the real relaxation need not give two, whereas
the square of the integer 3t−4 is at least one. -/
theorem double_round (k t : ℕ) (hk : 4 ≤ k) :
    2 ≤ ((k:ℝ)-1)*(k+2)/6 - 3*((k%2:ℕ):ℝ) + (3*(t:ℝ)-k+1)^2/3 := by
  by_cases h4 : k=4
  · subst k
    norm_num
    nlinarith [sq_nonneg (3*(t:ℝ)-4+1)]
  by_cases h5 : k=5
  · subst k
    have gap : 1 ≤ (3*(t:ℝ)-5+1)^2 := by
      by_cases ct : t ≤ 1
      · have : (t:ℝ) ≤ 1 := by exact_mod_cast ct
        nlinarith
      have : (2:ℝ) ≤ t := by exact_mod_cast (show 2 ≤ t by omega)
      nlinarith
    norm_num
    linarith
  have h6 : (6:ℝ) ≤ k := by exact_mod_cast (show 6 ≤ k by omega)
  have parity : ((k%2:ℕ):ℝ) ≤ 1 := by exact_mod_cast (show k%2 ≤ 1 by omega)
  nlinarith only [h6,parity,sq_nonneg (3*(t:ℝ)-k+1),sq_nonneg ((k:ℝ)-6)]

theorem double_gap (k u v t s : ℕ) (hk : 4 ≤ k) (small : u+v+t ≤ k) :
    2 ≤ doubleGap k u v t s ((k%2:ℕ):ℝ) := by
  have size : (4:ℝ) ≤ k := by exact_mod_cast hk
  have cap : (u:ℝ)+v+t ≤ k := by exact_mod_cast small
  have parity : ((k%2:ℕ):ℝ) ≤ 1 := by exact_mod_cast (show k%2 ≤ 1 by omega)
  rcases le_total (2*((u:ℝ)+v)) k with h|h
  · exact le_trans (by norm_num : (2:ℝ) ≤ 3)
      (double_small size (Nat.cast_nonneg _) (Nat.cast_nonneg _) cap h parity)
  exact (double_round k t hk).trans
    (double_large (Nat.cast_nonneg _) (Nat.cast_nonneg _) cap h)

/-- The absolute margin 2 is optimal for the supplied scalar constraints. -/
theorem double_gap_attained : doubleGap 5 2 2 1 0 1 = 2 := by
  norm_num [doubleGap]

theorem double_slack (k u v t s m : ℕ) (hk : 4 ≤ k) (hm : 2 ≤ m)
    (small : u+v+t ≤ k) (D : ℝ)
    (hd : D ≤ 2*((k:ℝ)*(k-1)) + 2*t*((k:ℝ)-1) +
      3*((m-2:ℕ):ℝ)*(2*((k^2/4:ℕ):ℝ)) +
      6*(u*((k:ℝ)-u) + ((v:ℝ)+s)*((k:ℝ)-v-s) - 2*u*s)) :
    D + 2 ≤ 5/2*((k:ℝ)*(k-1)) + 3*(m:ℝ)*(2*((k^2/4:ℕ):ℝ)) := by
  have gap := double_gap k u v t s hk small
  unfold doubleGap at gap
  rw [Nat.cast_sub hm,Nat.cast_ofNat] at hd
  linarith only [gap,hd,Cover.square_div_four k]

theorem double_arith (k u v t s m : ℕ) (hk : 4 ≤ k) (hm : 2 ≤ m)
    (small : u+v+t ≤ k) (st : s ≤ t) (D : ℝ)
    (hd : D ≤ 2*((k:ℝ)*(k-1)) + 2*t*((k:ℝ)-1) +
      3*((m-2:ℕ):ℝ)*(2*((k^2/4:ℕ):ℝ)) +
      6*(u*((k:ℝ)-u) + ((v:ℝ)+s)*((k:ℝ)-v-s) - 2*u*s)) :
    D/((k:ℝ)*(k-1)) ≤ 5/2 + 3*(m:ℝ)*Terminals.balancedFactor k := by
  have _original_constraint := st
  have n : (4:ℝ) ≤ k := by exact_mod_cast hk
  have p : (0:ℝ) < (k:ℝ)*(k-1) := mul_pos (by linarith) (by linarith)
  unfold Terminals.balancedFactor
  rw [div_le_iff₀ p,add_mul,mul_assoc (3*(m:ℝ)),div_mul_cancel₀ _ p.ne']
  linarith only [double_slack k u v t s m hk hm small D hd]

#print axioms double_gap
#print axioms double_gap_attained
#print axioms double_slack
#print axioms double_arith
end Centers
