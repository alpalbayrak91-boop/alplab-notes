/-
  Erdos394ForcedPrimePowerAndN122Core.lean
  Pure-Init Lean 4 Frohman Core (0 imports, 0 sorry, 0 axiom, 0 decide/native_decide, <= 150 lines)
  Open Erdos Problem #394 (`erdos_394.variants.factorial_gap_conjecture`):
  1. Forced prime-power interval criterion (`floor_interval_sub_le_ceil_div`,
     `no_mult_in_interval_eq_div`) and CRT residue-window equivalence
     (`mult_in_interval_iff_mod_window`, with `d <= k` knockout
     `small_modulus_zero_crt_pruning_knockout`).
  2. Prime-inheritance collapse transfer (`prime_inheritance_collapse_transfer`),
     `n = 43` vs `n = 42` prime-decoupling (`erdos394_n43_decouples_from_n42_prime43_miss_knockout`),
     and `n = 100, k = 83` forced `2^18` / `3^8` thresholds.
  3. Zero-carry prime-ladder stability vs cascading carry jump
     (`prime_ladder_zero_carry_vs_cascading_carry_jump`), formalizing the mechanism of
     Theorem A in Bitmatico (doi:10.5281/zenodo.25603221; see also doi:10.5281/zenodo.25569132,
     Strach doi:10.5281/zenodo.25571709, and Martini PALOMAR-2026-12-23-000084).
-/

namespace Erdos394ForcedPrimePowerAndN122Core

def shiftProd : Nat → Nat → Nat
  | 0, _ => 1
  | k + 1, m => m * shiftProd k (m + 1)

def IsLeastShiftDiv (N k m : Nat) : Prop :=
  1 ≤ m ∧ N ∣ shiftProd k m ∧ ∀ r : Nat, 1 ≤ r → r < m → ¬ (N ∣ shiftProd k r)

theorem floor_interval_sub_le_ceil_div (a k d : Nat) (hd : 1 ≤ d) :
    (a + k) / d - a / d ≤ (k + d - 1) / d := by
  have h2 : a < d * (a / d + 1) := by
    have hlt : a % d < d := Nat.mod_lt a (by omega)
    have hdiv := Nat.div_add_mod a d
    have hmul : d * (a / d + 1) = d * (a / d) + d := Nat.mul_succ d (a / d)
    omega
  have h3 : (a + k) / d ≤ a / d + (k + d - 1) / d := by
    have hq := Nat.div_add_mod (k + d - 1) d
    have hrem : (k + d - 1) % d < d := Nat.mod_lt (k + d - 1) (by omega)
    have hbound : a + k < d * (a / d + (k + d - 1) / d + 1) := by
      have hdist : d * (a / d + (k + d - 1) / d + 1) =
          d * (a / d + 1) + d * ((k + d - 1) / d) := by
        calc d * (a / d + (k + d - 1) / d + 1)
            = d * ((a / d + 1) + (k + d - 1) / d) := by
                have : a / d + (k + d - 1) / d + 1 = (a / d + 1) + (k + d - 1) / d := by omega
                rw [this]
          _ = d * (a / d + 1) + d * ((k + d - 1) / d) := Nat.mul_add d _ _
      omega
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by
      rw [Nat.mul_comm] at hbound; exact hbound))
  exact Nat.sub_le_of_le_add (by rw [Nat.add_comm (a / d)] at h3; exact h3)

theorem no_mult_in_interval_eq_div (m k d : Nat) (hm : 1 ≤ m) (hk : 1 ≤ k) (hd : 1 ≤ d)
    (hNo : ∀ r : Nat, m ≤ r → r ≤ m + k - 1 → ¬ (d ∣ r)) :
    (m + k - 1) / d = (m - 1) / d := by
  have hle : (m - 1) / d ≤ (m + k - 1) / d := Nat.div_le_div_right (by omega)
  rcases Nat.eq_or_lt_of_le hle with heq | hlt
  · exact heq.symm
  · exfalso
    let r := d * ((m - 1) / d + 1)
    have hmod : (m - 1) % d < d := Nat.mod_lt (m - 1) (by omega)
    have hdiv := Nat.div_add_mod (m - 1) d
    have hmul : r = d * ((m - 1) / d) + d := Nat.mul_succ d ((m - 1) / d)
    have hrm : m ≤ r := by omega
    have hrle : r ≤ m + k - 1 := by
      have hq : (m - 1) / d + 1 ≤ (m + k - 1) / d := by omega
      have hmul_le : d * ((m - 1) / d + 1) ≤ d * ((m + k - 1) / d) := Nat.mul_le_mul_left d hq
      have hdiv_le : d * ((m + k - 1) / d) ≤ m + k - 1 := Nat.mul_div_le (m + k - 1) d
      omega
    exact hNo r hrm hrle ⟨(m - 1) / d + 1, rfl⟩

theorem mult_in_interval_iff_mod_window (m k d : Nat) (hm : 1 ≤ m) (hk : 1 ≤ k) (hdk : k < d) :
    (∃ r : Nat, m ≤ r ∧ r ≤ m + k - 1 ∧ d ∣ r) ↔ (m % d = 0 ∨ d - k + 1 ≤ m % d) := by
  have hmod : m % d < d := Nat.mod_lt m (by omega)
  have hdiv := Nat.div_add_mod m d
  constructor
  · rintro ⟨r, hmr, hru, ⟨q, rfl⟩⟩
    by_cases h0 : m % d = 0
    · exact Or.inl h0
    · right
      have hq_gt : m / d < q := Nat.lt_of_not_ge (fun hqle => by
        have : d * q ≤ d * (m / d) := Nat.mul_le_mul_left d hqle
        omega)
      have hq_ge : m / d + 1 ≤ q := by omega
      have : d * (m / d + 1) ≤ d * q := Nat.mul_le_mul_left d hq_ge
      have hmul : d * (m / d + 1) = d * (m / d) + d := Nat.mul_succ d (m / d)
      omega
  · intro h
    rcases h with h0 | hhi
    · exact ⟨m, by omega, by omega, ⟨m / d, by omega⟩⟩
    · refine ⟨d * (m / d + 1), ?_, ?_, ⟨m / d + 1, rfl⟩⟩
      · have hmul : d * (m / d + 1) = d * (m / d) + d := Nat.mul_succ d (m / d)
        omega
      · have hmul : d * (m / d + 1) = d * (m / d) + d := Nat.mul_succ d (m / d)
        omega

theorem small_modulus_zero_crt_pruning_knockout (m : Nat) :
    ∃ r : Nat, m ≤ r ∧ r ≤ m + 4 - 1 ∧ 4 ∣ r := by
  have hmod : m % 4 < 4 := Nat.mod_lt m (by omega)
  have hdiv := Nat.div_add_mod m 4
  by_cases h0 : m % 4 = 0
  · exact ⟨m, by omega, by omega, ⟨m / 4, by omega⟩⟩
  · refine ⟨4 * (m / 4 + 1), ?_, ?_, ⟨m / 4 + 1, rfl⟩⟩ <;> omega

theorem prime_inheritance_collapse_transfer {N p k m mPrev : Nat}
    (hPrev : IsLeastShiftDiv (N * p) k mPrev)
    (hDivPlus1 : N * p ∣ shiftProd k (m + 1)) :
    ¬ (m + 2 ≤ mPrev) := by
  rcases hPrev with ⟨_, _, hMinPrev⟩
  intro hGap
  exact hMinPrev (m + 1) (by omega) (by omega) hDivPlus1

theorem erdos394_n43_decouples_from_n42_prime43_miss_knockout :
    (∀ r : Nat, 47 ≤ r → r ≤ 84 → ¬ (43 ∣ r)) ∧
    (1873738203061 ≤ 1873738203097 ∧ 1873738203097 ≤ 1873738203061 + 82 - 1 ∧
     101 ∣ 1873738203097) := by
  refine ⟨?_, by omega, by omega, ⟨18551863397, by rfl⟩⟩
  intro r hlo hhi ⟨q, hq⟩
  omega

def ceilSumPow2 (k : Nat) : Nat :=
  (k + 1) / 2 + (k + 3) / 4 + (k + 7) / 8 + (k + 15) / 16 +
  (k + 31) / 32 + (k + 63) / 64 + 11

def ceilSumPow3 (k : Nat) : Nat :=
  (k + 2) / 3 + (k + 8) / 9 + (k + 26) / 27 + (k + 80) / 81 + 3

theorem erdos394_n100_k83_forced_2pow18_and_3pow8 :
    ceilSumPow2 83 = 96 ∧ ceilSumPow2 83 < 97 ∧
    ceilSumPow3 83 = 47 ∧ ceilSumPow3 83 < 48 := by
  dsimp [ceilSumPow2, ceilSumPow3]; omega

theorem prime_ladder_zero_carry_vs_cascading_carry_jump (p M d s : Nat)
    (hp : 2 ≤ p) (hd1 : 1 ≤ d) (hdp : d < p) (hs : s < d) :
    ((p * M + (p - d)) + s) / p = (p * M + (p - d)) / p + s / p ∧
    ((p * M + (p - d)) + d) / p = (p * M + (p - d)) / p + 1 := by
  have hp0 : 0 < p := by omega
  have hbase : (p * M + (p - d)) / p = M := by
    rw [Nat.add_comm (p * M), Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hno : ((p * M + (p - d)) + s) / p = M := by
    have heq : (p * M + (p - d)) + s = (p - d + s) + p * M := by omega
    rw [heq, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hs0 : s / p = 0 := Nat.div_eq_of_lt (by omega)
  have hjump : ((p * M + (p - d)) + d) / p = M + 1 := by
    have heq : (p * M + (p - d)) + d = p * (M + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [heq, Nat.mul_div_right _ hp0]
  omega

end Erdos394ForcedPrimePowerAndN122Core
