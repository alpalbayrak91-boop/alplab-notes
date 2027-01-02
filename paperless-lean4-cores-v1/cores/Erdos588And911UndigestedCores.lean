/-
  Erdos #588 & Erdos #911 — Pure-Init Lean 4 Frohman Cores
  Sources:
  - Erdos #588 (PALOMAR-2026-12-18-000143, tokengr1nder/Erdos588@aebd8ab627eee5789942ed4939baf9f8d441126b,
    Hexagon 2612.01655v1 "Human understanding: no parts", 208 files, ~35,000 lines):
    Sweep-line mod-k phase boundary crossing, pigeonhole phase selection, and 3-bank packet exclusion.
  - Erdos #911 (PALOMAR-2026-12-09-000058, miraleung/formal-conjectures-proofs/erdos-911,
    Hexagon 2611.00762v1 "Human understanding: no parts", 12 files, ~55,000 lines):
    Peeled dyadic degree-band 7/32 edge retention vs 2^48 > 2^42 geometric multiplier squeeze.
  Constraints: 0 imports, 0 sorry, 0 axiom, 0 decide/native_decide, <= 150 lines.
-/

namespace Erdos588And911UndigestedCores

/-! ### Part 1: Erdos #588 Sweep Phase Averaging & Additive Packet Exclusion -/

theorem sweep_boundary_cross_iff_high_rem {a d k : Nat} (hd : d < k) :
    a / k ≠ (a + d) / k ↔ k - d ≤ a % k := by
  have hk0 : 0 < k := by omega
  have hdiv : a = k * (a / k) + a % k := (Nat.div_add_mod a k).symm
  have hrem : a % k < k := Nat.mod_lt a hk0
  constructor
  · intro hne
    by_cases hhigh : k - d ≤ a % k
    · exact hhigh
    · exfalso
      have hlt : a % k + d < k := by omega
      have hsum : a + d = (a % k + d) + k * (a / k) := by omega
      have heq : (a + d) / k = a / k := by
        rw [hsum, Nat.add_mul_div_left _ _ hk0, Nat.div_eq_of_lt hlt, Nat.zero_add]
      exact hne heq.symm
  · intro hhigh heq
    have hlt2 : a % k + d - k < k := by omega
    have hsum : a + d = (a % k + d - k) + k * (a / k + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    have hnext : (a + d) / k = a / k + 1 := by
      rw [hsum, Nat.add_mul_div_left _ _ hk0, Nat.div_eq_of_lt hlt2, Nat.zero_add]
    omega

theorem mod_shift_inj_on_period {k l s u : Nat}
    (hs : s < k) (hu : u < k) (heq : (l + s) % k = (l + u) % k) : s = u := by
  have h1 := Nat.div_add_mod (l + s) k
  have h2 := Nat.div_add_mod (l + u) k
  have hcancel : k * ((l + s) / k) + u = k * ((l + u) / k) + s := by omega
  by_cases hq : (l + s) / k = (l + u) / k
  · rw [hq] at hcancel; omega
  · by_cases hlt : (l + s) / k < (l + u) / k
    · have hstep := Nat.mul_le_mul_left k (show (l + s) / k + 1 ≤ (l + u) / k by omega)
      rw [Nat.mul_add, Nat.mul_one] at hstep; omega
    · have hstep := Nat.mul_le_mul_left k (show (l + u) / k + 1 ≤ (l + s) / k by omega)
      rw [Nat.mul_add, Nat.mul_one] at hstep; omega

def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sumRange f m + f m

theorem exists_phase_le_avg : ∀ (k : Nat) (f : Nat → Nat), 0 < k → ∃ s < k, k * f s ≤ sumRange f k
  | 0, _, hk => absurd hk (by omega)
  | 1, f, _ => ⟨0, by omega, by simp [sumRange]⟩
  | k + 2, f, _ => by
      rcases exists_phase_le_avg (k + 1) f (by omega) with ⟨s, hs, hle⟩
      by_cases hlast : f (k + 1) ≤ f s
      · refine ⟨k + 1, by omega, ?_⟩
        have h1 := Nat.mul_le_mul_left (k + 1) hlast
        change ((k + 1) + 1) * f (k + 1) ≤ sumRange f (k + 1) + f (k + 1)
        rw [Nat.add_one_mul]; omega
      · refine ⟨s, by omega, ?_⟩
        change ((k + 1) + 1) * f s ≤ sumRange f (k + 1) + f (k + 1)
        rw [Nat.add_one_mul]; omega

theorem sweep_phase_pigeonhole_bound {k n : Nat} (mass : Nat → Nat)
    (hk : 0 < k) (hsum : sumRange mass k ≤ n * n) : ∃ s < k, k * mass s ≤ n * n := by
  rcases exists_phase_le_avg k mass hk with ⟨s, hs, hle⟩
  exact ⟨s, hs, Nat.le_trans hle hsum⟩

theorem sweep_unbounded_collinearity_knockout {k l s : Nat} (hk : 0 < k) :
    (l + s) / k ≠ (l + s + k) / k := by
  rw [Nat.add_div_right (l + s) hk]; omega

theorem packet_three_bank_exclusion_cap {K b0 b1 b2 pool : Nat}
    (h0 : b0 ≤ K) (h1 : b1 ≤ K) (h2 : b2 ≤ K) (hpool : 3 * K < pool) :
    b0 + b1 + b2 ≤ 3 * K ∧ 1 ≤ pool - (b0 + b1 + b2) := by
  omega

/-! ### Part 2: Erdos #911 Dyadic Peeled-Band Retention & Geometric Multiplier Contradiction -/

theorem sumRange_pow2_add_one : ∀ n : Nat, sumRange (fun j => 2 ^ j) n + 1 = 2 ^ n
  | 0 => rfl
  | n + 1 => by
      have ih := sumRange_pow2_add_one n
      change (sumRange (fun j => 2 ^ j) n + 2 ^ n) + 1 = 2 ^ (n + 1)
      rw [Nat.pow_succ]; omega

theorem dyadic_pow2_prefix_le_twice (m D : Nat) (hD : 2 ^ m ≤ D) :
    sumRange (fun j => 2 ^ j) (m + 1) ≤ 2 * D := by
  have h1 := sumRange_pow2_add_one (m + 1)
  rw [Nat.pow_succ] at h1; omega

theorem erdos911_peeled_bands_retain_seven_thirtyseconds {eG0 eF0 peelLoss surv : Nat}
    (hbip : eG0 ≤ 4 * eF0) (hloss : 32 * peelLoss ≤ eG0) (hcov : eF0 ≤ surv + peelLoss) :
    7 * eG0 ≤ 32 * surv := by
  omega

theorem erdos911_dyadic_band_geometric_contradiction {eG0 surv M0 : Nat}
    (he : 0 < eG0) (hM0 : 0 < M0) (hlow : 7 * eG0 ≤ 32 * surv)
    (hhigh : (2 ^ 48 * M0) * surv ≤ (2 ^ 42 * M0) * eG0) :
    4 * (1 + 2 ^ 19) ≤ 3 * 2 ^ 21 ∧ False := by
  have h1 : (2 ^ 48 * surv) * M0 ≤ (2 ^ 42 * eG0) * M0 := by
    have ha : (2 ^ 48 * surv) * M0 = (2 ^ 48 * M0) * surv := by ac_rfl
    have hb : (2 ^ 42 * eG0) * M0 = (2 ^ 42 * M0) * eG0 := by ac_rfl
    omega
  have h2 : 2 ^ 48 * surv ≤ 2 ^ 42 * eG0 := Nat.le_of_mul_le_mul_right h1 hM0
  exact ⟨by omega, by omega⟩

theorem erdos911_insufficient_gain_multiplier_knockout :
    ∃ eG0 surv M0 : Nat, 0 < eG0 ∧ 0 < M0 ∧ 7 * eG0 ≤ 32 * surv ∧
      (2 ^ 42 * M0) * surv ≤ (2 ^ 42 * M0) * eG0 :=
  ⟨32, 7, 1, by omega, by omega, by omega, by omega⟩

end Erdos588And911UndigestedCores
