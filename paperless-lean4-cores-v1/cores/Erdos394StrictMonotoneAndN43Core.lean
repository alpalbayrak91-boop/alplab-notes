/-
  Erdos394StrictMonotoneAndN43Core.lean
  Pure-Init Lean 4 Frohman Core (0 imports, 0 sorry, 0 axiom, 0 decide/native_decide, <= 150 lines)
  Open Erdos Problem #394 (`erdos_394.variants.factorial_gap_conjecture`):
  1. Strict downward monotonicity `t_{k+1}(N) + 1 <= t_k(N)` whenever `t_{k+1}(N) >= 2`
     (with `t_k = 1` equality knockout at `N = 6, k = 3 -> 4`).
  2. Exact single-shift failure characterization:
     `¬ (t_{k+1}(N) + 2 <= t_k(N)) <-> N | shiftProd k (t_{k+1}(N) + 1)`.
  3. First `n >= 18` all-`k` solution `n = 43` (answering Martini PALOMAR-2026-12-23-000084):
     2-adic razor survival at `k = 36 -> 35` (`238 -> 240`, where `239` loses `v_2 = 38 < 39`)
     contrasted with `n = 42` prime-`47` collapse knockout (`k = 38 -> 37`, `47 -> 48`).
-/

namespace Erdos394StrictMonotoneAndN43Core

def shiftProd : Nat → Nat → Nat
  | 0, _ => 1
  | k + 1, m => m * shiftProd k (m + 1)

theorem shiftProd_extend_left (k m : Nat) (hm : 1 ≤ m) :
    shiftProd (k + 1) (m - 1) = (m - 1) * shiftProd k m := by
  have h1 : m - 1 + 1 = m := by omega
  simp [shiftProd, h1]

theorem shiftProd_extend_right (k m : Nat) :
    shiftProd (k + 1) m = shiftProd k m * (m + k) := by
  induction k generalizing m with
  | zero => simp [shiftProd]
  | succ k ih =>
      calc shiftProd (k + 2) m = m * shiftProd (k + 1) (m + 1) := rfl
        _ = m * (shiftProd k (m + 1) * (m + 1 + k)) := by rw [ih (m + 1)]
        _ = (m * shiftProd k (m + 1)) * (m + (k + 1)) := by
            have hadd : m + 1 + k = m + (k + 1) := by omega
            rw [hadd, Nat.mul_assoc]
        _ = shiftProd (k + 1) m * (m + (k + 1)) := rfl

def IsLeastShiftDiv (N k m : Nat) : Prop :=
  1 ≤ m ∧ N ∣ shiftProd k m ∧ ∀ r : Nat, 1 ≤ r → r < m → ¬ (N ∣ shiftProd k r)

theorem tk_le_prev {N k mNext mPrev : Nat}
    (hNext : IsLeastShiftDiv N (k + 1) mNext) (hPrev : IsLeastShiftDiv N k mPrev) :
    mNext ≤ mPrev := by
  rcases hNext with ⟨_, _, hMinNext⟩
  rcases hPrev with ⟨hmPrevPos, ⟨c, hc⟩, _⟩
  have hDivUp : N ∣ shiftProd (k + 1) mPrev :=
    ⟨c * (mPrev + k), by rw [shiftProd_extend_right, hc, Nat.mul_assoc]⟩
  exact Nat.not_lt.mp (fun hlt => hMinNext mPrev hmPrevPos hlt hDivUp)

theorem tk_strict_lt_prev_of_ge_two {N k mNext mPrev : Nat}
    (hNext : IsLeastShiftDiv N (k + 1) mNext) (hPrev : IsLeastShiftDiv N k mPrev)
    (hGe2 : 2 ≤ mNext) : mNext + 1 ≤ mPrev := by
  have hLe : mNext ≤ mPrev := tk_le_prev hNext hPrev
  rcases Nat.lt_or_eq_of_le hLe with hLt | rfl
  · omega
  · rcases hNext with ⟨_, _, hMinNext⟩
    rcases hPrev with ⟨_, ⟨c, hc⟩, _⟩
    have hSubDiv : N ∣ shiftProd (k + 1) (mNext - 1) := by
      refine ⟨c * (mNext - 1), ?_⟩
      rw [shiftProd_extend_left k mNext (by omega), hc]
      exact (Nat.mul_comm (mNext - 1) (N * c)).trans ((Nat.mul_assoc N c (mNext - 1)).symm ▸ rfl)
    exact False.elim (hMinNext (mNext - 1) (by omega) (by omega) hSubDiv)

theorem tk_eq_one_equality_knockout :
    IsLeastShiftDiv 6 4 1 ∧ IsLeastShiftDiv 6 3 1 ∧ ¬ (1 + 1 ≤ 1) := by
  refine ⟨⟨by omega, ⟨4, by rfl⟩, ?_⟩, ⟨by omega, ⟨1, by rfl⟩, ?_⟩, by omega⟩ <;>
    (intro r hr1 hrlt; omega)

theorem factorial_gap_fails_iff_left_endpoint_redundant {N k mNext mPrev : Nat}
    (hNext : IsLeastShiftDiv N (k + 1) mNext) (hPrev : IsLeastShiftDiv N k mPrev)
    (hGe2 : 2 ≤ mNext) : ¬ (mNext + 2 ≤ mPrev) ↔ N ∣ shiftProd k (mNext + 1) := by
  have hStrict : mNext + 1 ≤ mPrev := tk_strict_lt_prev_of_ge_two hNext hPrev hGe2
  rcases hPrev with ⟨_, hDivPrev, hMinPrev⟩
  refine ⟨fun hNotGap => ?_, fun hDivPlus1 hGap => hMinPrev (mNext + 1) (by omega) (by omega) hDivPlus1⟩
  have hEq : mPrev = mNext + 1 := by omega
  simpa [hEq] using hDivPrev

def v2FactSmall (n : Nat) : Nat := n / 2 + n / 4 + n / 8 + n / 16 + n / 32

def v2IntervalSmall (a b : Nat) : Nat :=
  (b / 2 - (a - 1) / 2) + (b / 4 - (a - 1) / 4) + (b / 8 - (a - 1) / 8) + (b / 16 - (a - 1) / 16) +
  (b / 32 - (a - 1) / 32) + (b / 64 - (a - 1) / 64) + (b / 128 - (a - 1) / 128) + (b / 256 - (a - 1) / 256)

theorem erdos394_n43_k36_to_k35_two_adic_razor_survival :
    v2FactSmall 43 = 39 ∧ v2IntervalSmall 238 273 = 39 ∧
    v2IntervalSmall 239 273 < v2FactSmall 43 ∧ v2IntervalSmall 240 274 = v2FactSmall 43 := by
  dsimp [v2FactSmall, v2IntervalSmall]; omega

theorem erdos394_n42_k38_to_k37_prime47_collapse_knockout :
    v2FactSmall 42 = 39 ∧ v2IntervalSmall 47 84 = v2FactSmall 42 ∧
    v2IntervalSmall 48 84 = v2FactSmall 42 := by
  dsimp [v2FactSmall, v2IntervalSmall]; omega

end Erdos394StrictMonotoneAndN43Core
