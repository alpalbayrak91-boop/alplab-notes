/- Erdos52CoreSumProductCore.lean: Pure-Init (0 imports/sorry/decide) Frohman Core for Erdos #52
   Source: jxzd123452/erdos-52-lean (commit_sha:82bf06a5a58cb4b6a9390ceec41bb42fb70d13ef,
   PALOMAR-2026-12-18-000108, 627 files) vs Bloom-Sawin-Schildkraut-Zhelezov (arXiv:2605.28781). -/
namespace Erdos52Core

def DvdInt (d a : Int) : Prop := ∃ q : Int, a = d * q
theorem dvdInt_zero (d : Int) : DvdInt d 0 := ⟨0, by simp⟩
theorem dvdInt_add {d a b : Int} (ha : DvdInt d a) (hb : DvdInt d b) : DvdInt d (a + b) := by
  rcases ha with ⟨qa, rfl⟩; rcases hb with ⟨qb, rfl⟩; exact ⟨qa + qb, (Int.mul_add d qa qb).symm⟩
theorem dvdInt_neg {d a : Int} (ha : DvdInt d a) : DvdInt d (-a) := by
  rcases ha with ⟨qa, rfl⟩; exact ⟨-qa, (Int.mul_neg d qa).symm⟩

def sumInt (x : Nat → Int) : Nat → Int | 0 => 0 | k + 1 => sumInt x k + x k
def sumExcept (x : Nat → Int) (i0 : Nat) : Nat → Int
  | 0 => 0 | k + 1 => sumExcept x i0 k + (if k = i0 then 0 else x k)

theorem sumExcept_eq_sumInt_of_le (x : Nat → Int) (i0 : Nat) :
    ∀ m, m ≤ i0 → sumExcept x i0 m = sumInt x m
  | 0, _ => rfl
  | m + 1, hle => by
      have hne : m ≠ i0 := by omega
      dsimp [sumExcept, sumInt]; simp only [hne, ↓reduceIte]
      rw [sumExcept_eq_sumInt_of_le x i0 m (by omega)]

theorem sumInt_eq_add_sumExcept (x : Nat → Int) (i0 : Nat) :
    ∀ k, i0 < k → sumInt x k = x i0 + sumExcept x i0 k
  | 0, h => absurd h (by omega)
  | k + 1, h => by
      by_cases htop : k = i0
      · subst htop; dsimp [sumInt, sumExcept]; simp only [↓reduceIte]
        rw [sumExcept_eq_sumInt_of_le x k k (Nat.le_refl k)]; omega
      · have ih := sumInt_eq_add_sumExcept x i0 k (by omega)
        dsimp [sumInt, sumExcept]; simp only [htop, ↓reduceIte]; omega

theorem dvdInt_sumExcept (x : Nat → Int) (d : Int) (i0 : Nat) :
    ∀ k, (∀ j < k, j ≠ i0 → DvdInt d (x j)) → DvdInt d (sumExcept x i0 k)
  | 0, _ => dvdInt_zero d
  | k + 1, hall => by
      dsimp [sumExcept]
      refine dvdInt_add (dvdInt_sumExcept x d i0 k (fun j hj hne => hall j (by omega) hne)) ?_
      by_cases htop : k = i0
      · simp only [htop, ↓reduceIte]; exact dvdInt_zero d
      · simp only [htop, ↓reduceIte]; exact hall k (by omega) htop

theorem zero_sum_isolated_divisor_impossible (x : Nat → Int) (d : Int) (i0 k : Nat)
    (hi0 : i0 < k) (hzero : sumInt x k = 0)
    (hall : ∀ j < k, j ≠ i0 → DvdInt d (x j)) (hnot : ¬ DvdInt d (x i0)) : False := by
  have hsp := sumInt_eq_add_sumExcept x i0 k hi0
  have hrest := dvdInt_sumExcept x d i0 k hall
  have hxi0 : x i0 = - sumExcept x i0 k := by omega
  rw [hxi0] at hnot; exact hnot (dvdInt_neg hrest)

theorem laurent_isolated_prime_unique_root (g q1 q2 S : Int) (hg : g ≠ 0)
    (h1 : g * q1 + S = 0) (h2 : g * q2 + S = 0) : q1 = q2 := by
  have hdiff : g * (q1 - q2) = 0 := by rw [Int.mul_sub]; omega
  rcases Int.mul_eq_zero.mp hdiff with hg0 | hq0
  · exact absurd hg0 hg
  · omega

theorem laurent_shared_prime_family_knockout (g q1 q2 : Int) (hne : q1 ≠ q2) :
    g * q1 + (-g) * q1 = 0 ∧ g * q2 + (-g) * q2 = 0 ∧ q1 ≠ q2 := by
  refine ⟨?_, ?_, hne⟩ <;> rw [Int.neg_mul, Int.add_right_neg]

def sumNat (r : Nat → Nat) : Nat → Nat | 0 => 0 | M + 1 => sumNat r M + r M
def sumSqNat (r : Nat → Nat) : Nat → Nat | 0 => 0 | M + 1 => sumSqNat r M + r M * r M

theorem two_mul_le_add_sq_ord (a d : Nat) : 2 * (a * (a + d)) ≤ a * a + (a + d) * (a + d) := by
  rw [Nat.mul_add a a d, Nat.mul_add 2 (a * a) (a * d), Nat.add_mul a d (a + d),
    Nat.mul_add a a d, Nat.mul_add d a d, Nat.mul_comm d a]; omega

theorem two_mul_le_add_sq (a b : Nat) : 2 * (a * b) ≤ a * a + b * b := by
  by_cases h : a ≤ b
  · have hb : b = a + (b - a) := by omega
    rw [hb]; exact two_mul_le_add_sq_ord a (b - a)
  · have ha : a = b + (a - b) := by omega
    have h1 := two_mul_le_add_sq_ord b (a - b)
    rw [← ha, Nat.mul_comm b a, Nat.add_comm (b * b) (a * a)] at h1; exact h1

theorem cross_term_bound (r : Nat → Nat) (x : Nat) :
    ∀ M, 2 * (sumNat r M * x) ≤ sumSqNat r M + M * (x * x)
  | 0 => by simp [sumNat, sumSqNat]
  | M + 1 => by
      have ih := cross_term_bound r x M; have hloc := two_mul_le_add_sq (r M) x; dsimp [sumNat, sumSqNat]
      have hl : 2 * ((sumNat r M + r M) * x) = 2 * (sumNat r M * x) + 2 * (r M * x) := by rw [Nat.add_mul, Nat.mul_add]
      have hr : (M + 1) * (x * x) = M * (x * x) + x * x := Nat.add_one_mul M (x * x); omega

theorem cauchy_schwarz_nat (r : Nat → Nat) :
    ∀ M, sumNat r M * sumNat r M ≤ M * sumSqNat r M
  | 0 => by simp [sumNat, sumSqNat]
  | M + 1 => by
      have ih := cauchy_schwarz_nat r M; have hcr := cross_term_bound r (r M) M; dsimp [sumNat, sumSqNat]
      have hexp : (sumNat r M + r M) * (sumNat r M + r M) =
          sumNat r M * sumNat r M + 2 * (sumNat r M * r M) + r M * r M := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (r M) (sumNat r M)]; omega
      have hrhs : (M + 1) * (sumSqNat r M + r M * r M) =
          M * sumSqNat r M + M * (r M * r M) + sumSqNat r M + r M * r M := by
        rw [Nat.add_one_mul, Nat.mul_add]; omega
      omega

theorem erdos52_energy_ceiling_forces_sum_product (rAdd rMul : Nat → Nat)
    (cardAdd cardMul N2 B : Nat) (hA : sumNat rAdd cardAdd = N2) (hM : sumNat rMul cardMul = N2)
    (hE : sumSqNat rAdd cardAdd * sumSqNat rMul cardMul ≤ B) :
    let K := if cardAdd ≤ cardMul then cardMul else cardAdd
    (N2 * N2) * (N2 * N2) ≤ (K * K) * B := by
  intro K
  have hcs1 : N2 * N2 ≤ cardAdd * sumSqNat rAdd cardAdd := by rw [← hA]; exact cauchy_schwarz_nat rAdd cardAdd
  have hcs2 : N2 * N2 ≤ cardMul * sumSqNat rMul cardMul := by rw [← hM]; exact cauchy_schwarz_nat rMul cardMul
  have hprod := Nat.mul_le_mul hcs1 hcs2
  have hcard : cardAdd * cardMul ≤ K * K := by
    dsimp [K]; by_cases hle : cardAdd ≤ cardMul
    · simp only [hle, ↓reduceIte]; exact Nat.mul_le_mul_right cardMul hle
    · simp only [hle, ↓reduceIte]; exact Nat.mul_le_mul_left cardAdd (by omega)
  have hmid : (cardAdd * sumSqNat rAdd cardAdd) * (cardMul * sumSqNat rMul cardMul) =
      (cardAdd * cardMul) * (sumSqNat rAdd cardAdd * sumSqNat rMul cardMul) := by ac_rfl
  rw [hmid] at hprod; exact Nat.le_trans hprod (Nat.mul_le_mul hcard hE)

theorem pos_units_rank_zero (u v : Nat) (h : u * v = 1) : u = 1 ∧ v = 1 := by
  by_cases hu0 : u = 0; · subst hu0; simp at h
  · by_cases hv0 : v = 0; · subst hv0; simp at h
    · by_cases hu1 : u = 1; · subst hu1; simp at h; exact ⟨rfl, h⟩
      · have := Nat.mul_le_mul (by omega : 2 ≤ u) (by omega : 1 ≤ v); omega

theorem bssz_real_degree_growth_collapse_knockout :
    ∀ m : Nat, 1 ≤ m →
      let cardA := 24 ^ (m + 1) * 3 ^ m
      3 ^ m * (24 ^ (2 * (m + 1)) * 6 ^ m) = 2 ^ m * (cardA * cardA) ∧
      3 ^ m * 192 ^ (m + 1) ≤ 2 ^ m * (cardA * cardA) := by
  intro m hm; induction m with
  | zero => exact absurd hm (by omega)
  | succ k ih =>
      by_cases hk0 : k = 0; · subst hk0; simp
      · rcases ih (by omega) with ⟨hprod, hsum⟩; dsimp at hprod hsum ⊢
        have he : 2 * (k + 2) = 2 * (k + 1) + 1 + 1 := by omega
        have hstep1 : 3 ^ (k + 1) * (24 ^ (2 * (k + 2)) * 6 ^ (k + 1)) =
            (3 * 6 * 24 * 24) * (3 ^ k * (24 ^ (2 * (k + 1)) * 6 ^ k)) := by
          rw [he, Nat.pow_succ 3 k, Nat.pow_succ 6 k, Nat.pow_succ 24, Nat.pow_succ 24]; ac_rfl
        have hstep2 : 2 ^ (k + 1) * ((24 ^ (k + 2) * 3 ^ (k + 1)) * (24 ^ (k + 2) * 3 ^ (k + 1))) =
            (2 * 3 * 3 * 24 * 24) * (2 ^ k * ((24 ^ (k + 1) * 3 ^ k) * (24 ^ (k + 1) * 3 ^ k))) := by
          rw [Nat.pow_succ 2 k, Nat.pow_succ 24 (k + 1), Nat.pow_succ 3 k]; ac_rfl
        have hstep3 : 3 ^ (k + 1) * 192 ^ (k + 2) = (3 * 192) * (3 ^ k * 192 ^ (k + 1)) := by
          rw [Nat.pow_succ 3 k, Nat.pow_succ 192 (k + 1)]; ac_rfl
        refine ⟨by rw [hstep1, hstep2, (rfl : 3 * 6 * 24 * 24 = 2 * 3 * 3 * 24 * 24), hprod], ?_⟩
        rw [hstep3, hstep2]; exact Nat.le_trans (Nat.mul_le_mul_left (3 * 192) hsum)
          (Nat.mul_le_mul_right _ (by omega : 3 * 192 ≤ 2 * 3 * 3 * 24 * 24))

end Erdos52Core
