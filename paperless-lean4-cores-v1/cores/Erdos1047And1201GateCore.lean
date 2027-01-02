/- Erdos1047And1201CoreGateCore.lean: Pure-Init (0 imports/sorry/decide) Frohman & Gate-1 Cores
   1. Erdos #1047 max_non_convex_components: KitaKen1/erdos-1047-max-nonconvex-components
      (tree_sha:87cc8666968b8228778fae5c5e54465128a864f6, 31160 lines): n<=1 convexity,
      n=2 Cassini peanut witness vs subcritical barrier, BalancedRaise +2 critical/discriminant core.
   2. Erdos #1201 Gate-1 Audit: lower density (liminf >= 3/4) without natural density existence. -/
namespace Erdos1047And1201Core

structure Zi where (re im : Int)
def ziAdd (a b : Zi) : Zi := ⟨a.re + b.re, a.im + b.im⟩
def ziSub (a b : Zi) : Zi := ⟨a.re - b.re, a.im - b.im⟩
def ziMul (a b : Zi) : Zi := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def normSq (z : Zi) : Int := z.re * z.re + z.im * z.im
theorem sq_int_nonneg : ∀ x : Int, 0 ≤ x * x
  | Int.ofNat n => Int.natCast_nonneg (n * n) | Int.negSucc n => Int.natCast_nonneg ((n + 1) * (n + 1))
theorem normSq_nonneg (z : Zi) : 0 ≤ normSq z := by
  have h1 := sq_int_nonneg z.re; have h2 := sq_int_nonneg z.im; dsimp [normSq]; omega
theorem int_parallelogram_1d (a b : Int) : (a + b) * (a + b) + (a - b) * (a - b) = 2 * (a * a) + 2 * (b * b) := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]; omega
theorem zi_parallelogram_law (u v : Zi) : normSq (ziAdd u v) + normSq (ziSub u v) = 2 * normSq u + 2 * normSq v := by
  dsimp [normSq, ziAdd, ziSub]; have h1 := int_parallelogram_1d u.re v.re; have h2 := int_parallelogram_1d u.im v.im; omega
theorem erdos1047_deg1_sublevel_midpoint_convex (r z w : Zi) (c2 : Int)
    (hz : normSq (ziSub z r) < c2) (hw : normSq (ziSub w r) < c2) : normSq (ziSub (ziAdd z w) (ziAdd r r)) < 4 * c2 := by
  have hshift : ziSub (ziAdd z w) (ziAdd r r) = ziAdd (ziSub z r) (ziSub w r) := by dsimp [ziSub, ziAdd]; congr 1 <;> omega
  rw [hshift]; have hp := zi_parallelogram_law (ziSub z r) (ziSub w r); have hn := normSq_nonneg (ziSub (ziSub z r) (ziSub w r)); omega
theorem erdos1047_deg2_cassini_midpoint_nonconvex_knockout :
    let A : Zi := ⟨2, 1⟩; let B : Zi := ⟨-2, 1⟩; let O : Zi := ⟨0, 0⟩; let M : Zi := ⟨0, 1⟩; let four : Zi := ⟨4, 0⟩
    ziAdd A B = ziAdd M M ∧ 25 * normSq (ziSub (ziMul A A) four) < 576 ∧
    25 * normSq (ziSub (ziMul B B) four) < 576 ∧ 25 * normSq (ziSub (ziMul O O) four) < 576 ∧
    576 < 25 * normSq (ziSub (ziMul M M) four) := by
  dsimp [ziAdd, ziSub, ziMul, normSq]; refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> omega
theorem erdos1047_deg2_subcritical_imag_axis_barrier (y S2 c4 : Int) (hS : 0 < S2) (hc : c4 < S2 * S2) :
    ¬ (normSq (ziSub (ziMul ⟨0, y⟩ ⟨0, y⟩) ⟨S2, 0⟩) ≤ c4) := by
  dsimp [ziSub, ziMul, normSq]
  have hy := sq_int_nonneg y; have hprod := Int.mul_nonneg hy (by omega : 0 ≤ S2); have hy4 := sq_int_nonneg (y * y)
  have h0 : 0 - y * y - S2 = -((y * y) + S2) := by omega
  have h1 : 0 * y + y * 0 - 0 = 0 := by omega
  rw [h0, h1, Int.neg_mul_neg, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm S2 (y * y)]; omega
theorem erdos1047_balanced_raise_critical_and_conjugate_disc (a b v : Int)
    (ha : 0 < a) (hv : 0 < v) (hsmall : v * (b * b) < 4 * (a * (a * a))) :
    let q0 := a * v; let q1 := -(b * v); let q2 := a * a
    0 < a * q0 ∧ a * q1 + b * q0 = 0 ∧ q1 * q1 - 4 * (q2 * q0) < 0 := by
  dsimp; have hc0 : 0 < a * (a * v) := Int.mul_pos ha (Int.mul_pos ha hv)
  have hc1 : a * -(b * v) + b * (a * v) = 0 := by rw [Int.mul_neg, show a * (b * v) = b * (a * v) by ac_rfl]; omega
  have hmul := Int.mul_lt_mul_of_pos_left hsmall hv
  rw [show (-(b * v)) * (-(b * v)) = v * (v * (b * b)) by rw [Int.neg_mul_neg]; ac_rfl,
      show 4 * ((a * a) * (a * v)) = v * (4 * (a * (a * a))) by ac_rfl]; exact ⟨hc0, hc1, by omega⟩
def maxNonConvexAns (n : Nat) : Nat := if n ≤ 1 then 0 else if n = 2 then 1 else if n = 3 then 2 else n
theorem erdos1047_step2_deficit_below_four_knockout :
    maxNonConvexAns 2 + 2 < maxNonConvexAns 4 ∧ maxNonConvexAns 3 + 2 < maxNonConvexAns 5 ∧
    (∀ n, 4 ≤ n → maxNonConvexAns (n + 2) = maxNonConvexAns n + 2) := by
  refine ⟨by simp [maxNonConvexAns], by simp [maxNonConvexAns], fun n hn => ?_⟩
  unfold maxNonConvexAns; repeat (first | omega | split)

def msd16Ge4 : Nat → Nat | 0 => 0 | n + 1 => if n + 1 < 16 then (if 4 ≤ n + 1 then 1 else 0) else msd16Ge4 ((n + 1) / 16)
def chi1201 (n : Nat) : Nat := if n % 4 == 0 then msd16Ge4 n else 1
def sumNat (f : Nat → Nat) : Nat → Nat | 0 => 0 | n + 1 => sumNat f n + f n
theorem msd16Ge4_le_one : ∀ n, msd16Ge4 n ≤ 1
  | 0 => by simp [msd16Ge4]
  | n + 1 => by
      unfold msd16Ge4; split
      · split <;> omega
      · exact msd16Ge4_le_one ((n + 1) / 16)
theorem chi1201_le_one (n : Nat) : chi1201 n ≤ 1 := by
  unfold chi1201; split
  · exact msd16Ge4_le_one n
  · omega
theorem sumNat_chi_upper : ∀ n, sumNat chi1201 n ≤ n
  | 0 => by simp [sumNat]
  | n + 1 => by have ih := sumNat_chi_upper n; have hc := chi1201_le_one n; dsimp [sumNat]; omega
theorem msd16_high_band : ∀ k n, 4 * 16 ^ k ≤ n → n < 16 * 16 ^ k → msd16Ge4 n = 1
  | 0, n, hlo, hhi => by
      cases n with
      | zero => simp at hlo
      | succ m => simp [msd16Ge4, show m + 1 < 16 by simp at hhi; omega, show 4 ≤ m + 1 by simp at hlo; omega]
  | k + 1, n, hlo, hhi => by
      have hp : 1 ≤ 16 ^ k := Nat.one_le_pow k 16 (by omega)
      have h16 : ¬ (n < 16) := by rw [Nat.pow_succ 16 k] at hlo; omega
      cases n with
      | zero => omega
      | succ m =>
          simp only [msd16Ge4, h16, ↓reduceIte]
          exact msd16_high_band k ((m + 1) / 16) (by rw [Nat.pow_succ 16 k] at hlo; omega) (by rw [Nat.pow_succ 16 k] at hhi; omega)
theorem msd16_low_band : ∀ k n, 16 ^ (k + 1) ≤ n → n < 4 * 16 ^ (k + 1) → msd16Ge4 n = 0
  | 0, n, hlo, hhi => by
      have h16 : ¬ (n < 16) := by simp at hlo; omega
      cases n with
      | zero => omega
      | succ m =>
          simp only [msd16Ge4, h16, ↓reduceIte]
          have hq1 : 1 ≤ (m + 1) / 16 := by simp at hlo; omega
          have hq4 : (m + 1) / 16 < 4 := by simp at hhi; omega
          cases hdiv : (m + 1) / 16 with
          | zero => omega
          | succ r => simp [msd16Ge4, show r + 1 < 16 by omega, show ¬ (4 ≤ r + 1) by omega]
  | k + 1, n, hlo, hhi => by
      have hp : 1 ≤ 16 ^ (k + 1) := Nat.one_le_pow (k + 1) 16 (by omega)
      have h16 : ¬ (n < 16) := by rw [Nat.pow_succ 16 (k + 1)] at hlo; omega
      cases n with
      | zero => omega
      | succ m =>
          simp only [msd16Ge4, h16, ↓reduceIte]
          exact msd16_low_band k ((m + 1) / 16) (by rw [Nat.pow_succ 16 (k + 1)] at hlo; omega) (by rw [Nat.pow_succ 16 (k + 1)] at hhi; omega)
theorem sumNat_const_one : ∀ a len, (∀ j, a ≤ j → j < a + len → chi1201 j = 1) → sumNat chi1201 (a + len) = sumNat chi1201 a + len
  | a, 0, _ => by simp
  | a, len + 1, hall => by
      rw [← Nat.add_assoc]; dsimp [sumNat]
      rw [sumNat_const_one a len (fun j h1 h2 => hall j h1 (by omega)), hall (a + len) (by omega) (by omega)]; omega
theorem chi_rem_nonzero (q r : Nat) (hr1 : 1 ≤ r) (hr3 : r ≤ 3) : chi1201 (4 * q + r) = 1 := by
  unfold chi1201; rw [beq_false_of_ne (by omega : (4 * q + r) % 4 ≠ 0)]; rfl
theorem sumNat_block4_step (q : Nat) : sumNat chi1201 (4 * (q + 1)) = sumNat chi1201 (4 * q) + chi1201 (4 * q) + 3 := by
  rw [show 4 * (q + 1) = (((4 * q) + 1) + 1 + 1) + 1 by omega]; dsimp [sumNat]
  rw [show (4 * q) + 1 + 1 = 4 * q + 2 by omega, show 4 * q + 2 + 1 = 4 * q + 3 by omega,
    chi_rem_nonzero q 1 (by omega) (by omega), chi_rem_nonzero q 2 (by omega) (by omega), chi_rem_nonzero q 3 (by omega) (by omega)]
theorem sumNat_block4_lower : ∀ q, 3 * q ≤ sumNat chi1201 (4 * q)
  | 0 => by simp [sumNat]
  | q + 1 => by have ih := sumNat_block4_lower q; rw [sumNat_block4_step]; omega
theorem sumNat_block4_low : ∀ a m, (∀ q, a ≤ q → q < a + m → msd16Ge4 (4 * q) = 0) → sumNat chi1201 (4 * (a + m)) = sumNat chi1201 (4 * a) + 3 * m
  | a, 0, _ => by simp
  | a, m + 1, hall => by
      rw [← Nat.add_assoc, sumNat_block4_step (a + m), sumNat_block4_low a m (fun q h1 h2 => hall q h1 (by omega))]
      have hc0 : chi1201 (4 * (a + m)) = 0 := by
        unfold chi1201; rw [beq_iff_eq.mpr (by omega : (4 * (a + m)) % 4 = 0)]; exact hall (a + m) (by omega) (by omega)
      rw [hc0]; omega
theorem erdos1201_lower_density_without_natural_density_knockout (k : Nat) :
    (∀ n, chi1201 n ≤ 1) ∧ (∀ q, 3 * q ≤ sumNat chi1201 (4 * q)) ∧
    15 * 16 ^ (k + 1) ≤ 16 * sumNat chi1201 (16 ^ (k + 1)) ∧
    16 * sumNat chi1201 (4 * 16 ^ (k + 1)) ≤ 13 * (4 * 16 ^ (k + 1)) := by
  refine ⟨chi1201_le_one, sumNat_block4_lower, ?_, ?_⟩
  · have hhi := sumNat_const_one (4 * 16 ^ k) (12 * 16 ^ k) (fun j h1 h2 => by
      unfold chi1201; split
      · exact msd16_high_band k j h1 (by omega)
      · rfl)
    have hlo := sumNat_block4_lower (16 ^ k); rw [show 16 ^ (k + 1) = 4 * 16 ^ k + 12 * 16 ^ k by rw [Nat.pow_succ 16 k]; omega, hhi]; omega
  · have hlow := sumNat_block4_low (4 * 16 ^ k) (12 * 16 ^ k) (fun q h1 h2 =>
      msd16_low_band k (4 * q) (by rw [Nat.pow_succ 16 k]; omega) (by rw [Nat.pow_succ 16 k]; omega))
    have hup := sumNat_chi_upper (4 * (4 * 16 ^ k))
    rw [show 4 * 16 ^ (k + 1) = 4 * (4 * 16 ^ k + 12 * 16 ^ k) by rw [Nat.pow_succ 16 k]; omega, hlow]; omega
end Erdos1047And1201Core
