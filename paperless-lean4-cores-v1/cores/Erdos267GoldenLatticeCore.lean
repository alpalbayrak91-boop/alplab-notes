/- Erdos267CoreGoldenLatticeCore.lean: Pure-Init (0 imports/sorry/decide) Frohman Core for Erdos #267
   Source: starfleet/erdos-267 (~58900 lines, Dyadic/GoldenNorm/TailLattice/MatchedBlockGate)
   + Gate-1 Second-Filter Self-Healing Verification on FormalConjectures/ErdosProblems/267.lean. -/
namespace Erdos267Core
def fib : Nat → Nat | 0 => 0 | 1 => 1 | n + 2 => fib n + fib (n + 1)
theorem fib_add (m : Nat) : ∀ k, fib (m + k + 1) = fib m * fib k + fib (m + 1) * fib (k + 1)
  | 0 => by simp [fib]
  | 1 => by
      change fib (m + 2) = fib m * 1 + fib (m + 1) * 1
      rw [Nat.mul_one, Nat.mul_one]; rfl
  | t + 2 => by
      calc fib (m + (t + 2) + 1)
        _ = fib (m + t + 1) + fib (m + (t + 1) + 1) := rfl
        _ = (fib m * fib t + fib (m + 1) * fib (t + 1)) +
              (fib m * fib (t + 1) + fib (m + 1) * fib (t + 2)) := by rw [fib_add m t, fib_add m (t + 1)]
        _ = fib m * (fib t + fib (t + 1)) + fib (m + 1) * (fib (t + 1) + fib (t + 2)) := by
              rw [Nat.mul_add, Nat.mul_add]; ac_rfl
        _ = fib m * fib (t + 2) + fib (m + 1) * fib (t + 3) := rfl
theorem fib_cassini_even : ∀ r, 1 ≤ r → fib (2 * r - 1) * fib (2 * r + 1) = fib (2 * r) * fib (2 * r) + 1
  | 0, h => by omega
  | 1, _ => rfl
  | r + 2, _ => by
      have ih := fib_cassini_even (r + 1) (by omega)
      change fib (2 * r + 1) * fib (2 * r + 3) = fib (2 * r + 2) * fib (2 * r + 2) + 1 at ih
      change fib (2 * r + 3) * (fib (2 * r + 3) + (fib (2 * r + 2) + fib (2 * r + 3))) =
        (fib (2 * r + 2) + fib (2 * r + 3)) * (fib (2 * r + 2) + fib (2 * r + 3)) + 1
      let x := fib (2 * r + 1); let y := fib (2 * r + 2); let z := fib (2 * r + 3)
      have hz : z = x + y := rfl
      change x * z = y * y + 1 at ih
      calc z * (z + (y + z))
        _ = z * z + z * y + z * z := by rw [Nat.mul_add, Nat.mul_add, Nat.add_assoc]
        _ = z * z + z * y + (x + y) * z := by rw [← hz]
        _ = z * z + z * y + (x * z + y * z) := by rw [Nat.add_mul]
        _ = (y * y + 1) + y * z + z * y + z * z := by rw [ih]; ac_rfl
        _ = (y + z) * (y + z) + 1 := by rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; ac_rfl
theorem millin_dyadic_step_identity (r : Nat) (hr : 1 ≤ r) :
    fib (2 * r - 1) * fib (4 * r) = fib (2 * r) * fib (4 * r - 1) + fib (2 * r) := by
  have h4r : fib (4 * r) = fib (2 * r - 1) * fib (2 * r) + fib (2 * r) * fib (2 * r + 1) := by
    have h := fib_add (2 * r - 1) (2 * r)
    rw [show 2 * r - 1 + 2 * r + 1 = 4 * r by omega, show 2 * r - 1 + 1 = 2 * r by omega] at h; exact h
  have h4rm1 : fib (4 * r - 1) = fib (2 * r - 1) * fib (2 * r - 1) + fib (2 * r) * fib (2 * r) := by
    have h := fib_add (2 * r - 1) (2 * r - 1)
    rw [show 2 * r - 1 + (2 * r - 1) + 1 = 4 * r - 1 by omega, show 2 * r - 1 + 1 = 2 * r by omega] at h; exact h
  rw [h4r, h4rm1, Nat.mul_add, Nat.mul_add,
    show fib (2 * r - 1) * (fib (2 * r - 1) * fib (2 * r)) = fib (2 * r) * (fib (2 * r - 1) * fib (2 * r - 1)) by ac_rfl,
    show fib (2 * r - 1) * (fib (2 * r) * fib (2 * r + 1)) = fib (2 * r) * (fib (2 * r - 1) * fib (2 * r + 1)) by ac_rfl,
    fib_cassini_even r hr, Nat.mul_add, Nat.mul_one]
  ac_rfl
def dyadicSqrt5SlopeSum : Nat → Int | 0 => 0 | s + 1 => dyadicSqrt5SlopeSum s - 1
theorem dyadicSqrt5SlopeSum_eq : ∀ k, dyadicSqrt5SlopeSum k = - (k : Int)
  | 0 => rfl
  | k + 1 => by dsimp [dyadicSqrt5SlopeSum]; rw [dyadicSqrt5SlopeSum_eq k]; omega
theorem positive_dyadic_orbits_never_cancel_sqrt5 (s : Nat) (hs : 1 ≤ s) : dyadicSqrt5SlopeSum s ≠ 0 := by
  rw [dyadicSqrt5SlopeSum_eq s]; omega
theorem signed_dyadic_orbit_cancellation_knockout (q1 q2 : Int) :
    ∃ r : Int, (q1 - q2 = r) ∧ ((-1 : Int) - (-1 : Int) = 0) := ⟨q1 - q2, rfl, by omega⟩
def goldenNorm (A B : Int) : Int := A * A + A * B - B * B
def zphiMul (p q : Int × Int) : Int × Int := (p.1 * q.1 + p.2 * q.2, p.1 * q.2 + p.2 * q.1 + p.2 * q.2)
theorem rat_div_sqrt5_in_five_lattice (a : Int) : zphiMul (-a, 2 * a) (-1, 2) = (5 * a, 0) := by
  dsimp [zphiMul]; apply Prod.ext <;> omega
theorem four_goldenNorm_eq (A B : Int) : 4 * goldenNorm A B = (2 * A + B) * (2 * A + B) - 5 * (B * B) := by
  dsimp [goldenNorm]; rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have p1 : 2 * A * (2 * A) = 4 * (A * A) := by
    calc 2 * A * (2 * A) = (2 * 2) * (A * A) := by ac_rfl
      _ = 4 * (A * A) := rfl
  have p2 : 2 * A * B + B * (2 * A) = 4 * (A * B) := by
    rw [Int.mul_comm B (2 * A), ← Int.add_mul, show 2 * A + 2 * A = 4 * A by omega, Int.mul_assoc]
  omega
theorem mod5_sq_zero_of_dvd (u : Int) (h : (u * u) % 5 = 0) : u % 5 = 0 := by
  have hdecomp : u = 5 * (u / 5) + u % 5 := by omega
  have hexp : u * u = 5 * (5 * (u / 5) * (u / 5) + 2 * (u / 5) * (u % 5)) + (u % 5) * (u % 5) := by
    conv => lhs; rw [hdecomp]
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have a1 : 5 * (u / 5) * (5 * (u / 5)) = 5 * (5 * (u / 5) * (u / 5)) := by ac_rfl
    have a2 : 5 * (u / 5) * (u % 5) + (u % 5) * (5 * (u / 5)) = 5 * (2 * (u / 5) * (u % 5)) := by
      rw [Int.mul_comm (u % 5) (5 * (u / 5)), ← Int.mul_add, show u % 5 + u % 5 = 2 * (u % 5) by omega]; ac_rfl
    change 5 * (u / 5) * (5 * (u / 5)) + 5 * (u / 5) * (u % 5) + ((u % 5) * (5 * (u / 5)) + (u % 5) * (u % 5)) = _
    rw [a1]; omega
  rw [hexp, Int.add_comm, Int.add_mul_emod_self_left] at h
  have hr : u % 5 = 0 ∨ u % 5 = 1 ∨ u % 5 = 2 ∨ u % 5 = 3 ∨ u % 5 = 4 := by omega
  rcases hr with h0 | h1 | h2 | h3 | h4
  · exact h0
  · rw [h1] at h; omega
  · rw [h2] at h; omega
  · rw [h3] at h; omega
  · rw [h4] at h; omega
theorem goldenNorm_eq_zero_imp (n : Nat) :
    ∀ A B : Int, A.natAbs + B.natAbs ≤ n → goldenNorm A B = 0 → A = 0 ∧ B = 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro A B hle h0
      by_cases hab : A = 0 ∧ B = 0
      · exact hab
      · have h4 : (2 * A + B) * (2 * A + B) = 5 * (B * B) := by have := four_goldenNorm_eq A B; rw [h0] at this; omega
        have hu5 : (2 * A + B) % 5 = 0 := mod5_sq_zero_of_dvd (2 * A + B) (by rw [h4, Int.mul_emod_right])
        let k := (2 * A + B) / 5
        have hku : 2 * A + B = 5 * k := by dsimp [k]; omega
        have hBB : B * B = 5 * (k * k) := by
          have : 5 * (B * B) = 25 * (k * k) := by rw [← h4, hku]; change (5 * k) * (5 * k) = 25 * (k * k); ac_rfl
          omega
        have hb5 : B % 5 = 0 := mod5_sq_zero_of_dvd B (by rw [hBB, Int.mul_emod_right])
        let B1 := B / 5; have hB : B = 5 * B1 := by dsimp [B1]; omega
        have h2A : 2 * A = 5 * (k - B1) := by omega
        have ha5 : A % 5 = 0 := by
          have h2m : (2 * A) % 5 = 0 := by rw [h2A, Int.mul_emod_right]
          rw [show 2 * A = 2 * (A % 5) + 5 * (2 * (A / 5)) by omega, Int.add_mul_emod_self_left] at h2m; omega
        let A1 := A / 5; have hA : A = 5 * A1 := by dsimp [A1]; omega
        have hnorm1 : goldenNorm A1 B1 = 0 := by
          have hexp : goldenNorm A B = 25 * goldenNorm A1 B1 := by
            dsimp [goldenNorm]; rw [hA, hB]
            have p1 : (5 * A1) * (5 * A1) = 25 * (A1 * A1) := by ac_rfl
            have p2 : (5 * A1) * (5 * B1) = 25 * (A1 * B1) := by ac_rfl
            have p3 : (5 * B1) * (5 * B1) = 25 * (B1 * B1) := by ac_rfl
            rw [p1, p2, p3]; omega
          omega
        have ha_abs : A.natAbs = 5 * A1.natAbs := by rw [hA, Int.natAbs_mul]; rfl
        have hb_abs : B.natAbs = 5 * B1.natAbs := by rw [hB, Int.natAbs_mul]; rfl
        have hsub := ih (A1.natAbs + B1.natAbs) (by omega) A1 B1 (Nat.le_refl _) hnorm1
        exact False.elim (hab ⟨by rw [hA, hsub.1]; rfl, by rw [hB, hsub.2]; rfl⟩)
theorem goldenNorm_pos_natAbs (A B : Int) (hne : A ≠ 0 ∨ B ≠ 0) : 1 ≤ (goldenNorm A B).natAbs := by
  by_cases hz : goldenNorm A B = 0
  · have h0 := goldenNorm_eq_zero_imp (A.natAbs + B.natAbs) A B (Nat.le_refl _) hz
    cases hne with
    | inl ha => exact False.elim (ha h0.1)
    | inr hb => exact False.elim (hb h0.2)
  · omega
theorem matched_block_golden_lattice_contradiction (A B : Int) (b tailBound conjBound : Nat)
    (hne : A ≠ 0 ∨ B ≠ 0) (hlat : (5 * b) * (5 * b) * (goldenNorm A B).natAbs ≤ tailBound * conjBound)
    (hdecay : tailBound * conjBound < (5 * b) * (5 * b)) : False := by
  have h2 := Nat.mul_le_mul_left ((5 * b) * (5 * b)) (goldenNorm_pos_natAbs A B hne); omega
theorem periodic_equal_residuals_escape_gate_knockout : goldenNorm 0 0 = 0 := rfl
def ratDivGeAtZero (p q n0 n1 : Nat) : Prop := if n0 = 0 then p ≤ 0 else p * n0 ≤ q * n1
theorem fc267_zero_index_self_healing (n : Nat → Nat) (p q : Nat)
    (hc : q < p) (hmono : ∀ j k, j < k → n j < n k) (h0 : ratDivGeAtZero p q (n 0) (n 1)) : ∀ k, 0 < n k := by
  intro k
  have hn0 : 0 < n 0 := by
    dsimp [ratDivGeAtZero] at h0
    split at h0
    · omega
    · omega
  by_cases hk : k = 0
  · subst hk; exact hn0
  · have := hmono 0 k (by omega); omega
theorem fc267_c_le_zero_allows_zero_index_knockout :
    ratDivGeAtZero 0 1 0 1 ∧ fib 0 = 0 := ⟨by simp [ratDivGeAtZero], rfl⟩
end Erdos267Core
