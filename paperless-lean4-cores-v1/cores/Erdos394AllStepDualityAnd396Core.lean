/- Erdos394AllStepDualityAnd396Core.lean: Pure-Init (<= 150 lines, 0 imports, 0 sorry, 0 decide)
   1. Open Erdos #394 factorial_gap_conjecture (FormalConjectures/ErdosProblems/394.lean:L123):
      All-step reciprocal factorial duality & doubly-infinite residual-valuation collapse progressions.
   2. Erdos #396 boundary self-healing (FormalConjectures/ErdosProblems/396.lean:L45). -/
namespace Erdos394AllStepAnd396Core
def fact : Nat → Nat | 0 => 1 | n + 1 => (n + 1) * fact n
def shiftProd (m : Nat) : Nat → Nat | 0 => 1 | k + 1 => m * shiftProd (m + 1) k
def descFact : Nat → Nat → Nat | _, 0 => 1 | n, k + 1 => n * descFact (n - 1) k
theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with | zero => simp [fact] | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih
theorem shiftProd_pos {m : Nat} (hm : 0 < m) (k : Nat) : 0 < shiftProd m k := by
  induction k generalizing m with | zero => simp [shiftProd] | succ k ih => exact Nat.mul_pos hm (ih (Nat.succ_pos m))
theorem dvd_fact {m n : Nat} (hm0 : 0 < m) (hmn : m ≤ n) : m ∣ fact n := by
  induction hmn with
  | refl => obtain ⟨c, rfl⟩ : ∃ c, m = c + 1 := ⟨m - 1, by omega⟩; exact ⟨fact c, rfl⟩
  | @step k _ ih => exact Nat.dvd_trans ih (Nat.dvd_mul_left (fact k) (k + 1))
theorem fact_mono {a b : Nat} (h : a ≤ b) : fact a ≤ fact b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    calc fact a ≤ 1 * fact m := by rw [Nat.one_mul]; exact ih
      _ ≤ (m + 1) * fact m := Nat.mul_le_mul_right (fact m) (Nat.succ_pos m)
theorem fact_strict_lt {a b : Nat} (hb : 2 ≤ b) (hlt : a < b) : fact a < fact b := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  have hlt2 := Nat.mul_lt_mul_of_pos_right (by omega : 1 < c + 1) (fact_pos c)
  rw [Nat.one_mul] at hlt2; exact Nat.lt_of_le_of_lt (fact_mono (by omega : a ≤ c)) hlt2
theorem fact_ge_two {r : Nat} (hr : 2 ≤ r) : 2 ≤ fact r := by
  have h2 : fact 2 = 2 := rfl; rw [← h2]; exact fact_mono hr
theorem fact_r_add_two_gt {r : Nat} (hr : 2 ≤ r) : r + 4 ≤ fact (r + 2) := by
  obtain ⟨d, rfl⟩ : ∃ d, r = d + 2 := ⟨r - 2, by omega⟩
  have hbase : 6 ≤ fact (d + 3) := by have h3 : fact 3 = 6 := rfl; rw [← h3]; exact fact_mono (by omega)
  have hstep : (d + 4) * 6 ≤ (d + 4) * fact (d + 3) := Nat.mul_le_mul_left (d + 4) hbase
  rw [show d + 2 + 2 = d + 4 by omega]
  change (d + 4) * 6 ≤ fact (d + 4) at hstep; omega
theorem fact_mul_shiftProd (m k : Nat) : fact m * shiftProd (m + 1) k = fact (m + k) := by
  induction k generalizing m with
  | zero => simp [shiftProd]
  | succ k ih =>
    calc fact m * shiftProd (m + 1) (k + 1)
      _ = ((m + 1) * fact m) * shiftProd (m + 2) k := by
          change fact m * ((m + 1) * shiftProd (m + 2) k) = _; rw [← Nat.mul_assoc, Nat.mul_comm (fact m) (m + 1)]
      _ = fact ((m + 1) + k) := ih (m + 1)
      _ = fact (m + (k + 1)) := by rw [Nat.add_assoc, Nat.add_comm 1 k]
theorem dvd_iff_of_mul_eq {a b x y : Nat} (ha : 0 < a) (hb : 0 < b)
    (heq : a * x = b * y) : b ∣ x ↔ a ∣ y := by
  refine ⟨fun ⟨q, hq⟩ => ?_, fun ⟨q, hq⟩ => ?_⟩ <;> subst hq
  · have h1 : b * (a * q) = b * y := by
      calc b * (a * q) = (a * b) * q := by rw [← Nat.mul_assoc, Nat.mul_comm b a]
        _ = b * y := by rw [Nat.mul_assoc]; exact heq
    exact ⟨q, (Nat.eq_of_mul_eq_mul_left hb h1).symm⟩
  · have h1 : a * x = a * (b * q) := by
      calc a * x = (b * a) * q := by rw [heq, ← Nat.mul_assoc]
        _ = a * (b * q) := by rw [Nat.mul_comm b a, Nat.mul_assoc]
    exact ⟨q, Nat.eq_of_mul_eq_mul_left ha h1⟩
theorem all_step_reciprocal_factorial_duality {n r s : Nat} (hr : r ≤ n) :
    fact n ∣ shiftProd (r + s + 1) (n - r) ↔ fact (r + s) ∣ shiftProd (n + 1) s := by
  have h1 := fact_mul_shiftProd (r + s) (n - r); rw [show (r + s) + (n - r) = n + s by omega] at h1
  exact dvd_iff_of_mul_eq (fact_pos (r + s)) (fact_pos n) (h1.trans (fact_mul_shiftProd n s).symm)
theorem all_step_floor_ge_r_add_two {n r m : Nat} (hr : 2 ≤ r) (hn : r + 1 ≤ n)
    (hm1 : 1 ≤ m) (hmlt : m < r + 2) : ¬ (fact n ∣ shiftProd m (n - r)) := by
  intro hdvd; have hp := shiftProd_pos (by omega : 0 < m) (n - r)
  have hle := Nat.le_of_dvd hp hdvd
  have hid := fact_mul_shiftProd (m - 1) (n - r); rw [show m - 1 + 1 = m by omega] at hid
  by_cases hmr : m ≤ r
  · have hlt := fact_strict_lt (by omega : 2 ≤ n) (by omega : (m - 1) + (n - r) < n)
    have hge : shiftProd m (n - r) ≤ fact (m - 1) * shiftProd m (n - r) := by
      simpa using Nat.mul_le_mul_right (shiftProd m (n - r)) (fact_pos (m - 1))
    omega
  · have hm_eq : m = r + 1 := by omega
    subst hm_eq; simp at hid hp hle; rw [show r + (n - r) = n by omega] at hid
    have h2 : 2 * shiftProd (r + 1) (n - r) ≤ fact r * shiftProd (r + 1) (n - r) :=
      Nat.mul_le_mul_right _ (fact_ge_two hr)
    omega
theorem doubly_infinite_all_step_residual_collapse_knockout {r q : Nat} (hr : 2 ≤ r) (hq : 1 ≤ q) :
    let n := fact (r + 2) * q - 1
    r + 2 ≤ n ∧ fact n ∣ shiftProd (r + 2) (n - r) ∧ fact n ∣ shiftProd (r + 3) (n - (r + 1)) ∧
    (∀ m, 1 ≤ m → m < r + 2 → ¬ (fact n ∣ shiftProd m (n - r))) ∧
    (∀ m, 1 ≤ m → m < r + 3 → ¬ (fact n ∣ shiftProd m (n - (r + 1)))) ∧
    Nat.gcd (r + 2) (fact n) = r + 2 := by
  intro n; have hf_big := fact_r_add_two_gt hr
  have hfq : fact (r + 2) ≤ fact (r + 2) * q := by simpa using Nat.mul_le_mul_left (fact (r + 2)) hq
  have hn_ge : r + 2 ≤ n := by omega
  have hn0 : n + 1 = fact (r + 2) * q := by omega
  have hd_r : fact n ∣ shiftProd (r + 2) (n - r) :=
    (all_step_reciprocal_factorial_duality (n := n) (r := r) (s := 1) (by omega)).2
      ⟨(r + 2) * q, by
        simp only [shiftProd, Nat.mul_one]; rw [hn0]
        change ((r + 2) * fact (r + 1)) * q = fact (r + 1) * ((r + 2) * q)
        ac_rfl⟩
  have hd_r1 : fact n ∣ shiftProd (r + 3) (n - (r + 1)) :=
    (all_step_reciprocal_factorial_duality (n := n) (r := r + 1) (s := 1) (by omega)).2
      ⟨q, by simp only [shiftProd, Nat.mul_one]; rw [hn0]⟩
  exact ⟨hn_ge, hd_r, hd_r1,
    fun m hm1 hmlt => all_step_floor_ge_r_add_two hr (by omega) hm1 hmlt,
    fun m hm1 hmlt => all_step_floor_ge_r_add_two (by omega : 2 ≤ r + 1) hn_ge hm1 hmlt,
    Nat.gcd_eq_left (dvd_fact (by omega) hn_ge)⟩
theorem step2_survival_with_step3_deep_collapse_knockout {q n : Nat} (hn : n = 2520 * q + 1853) :
    fact n ∣ shiftProd 4 (n - 2) ∧ ¬ (fact n ∣ shiftProd 5 (n - 3)) ∧ ¬ (fact n ∣ shiftProd 6 (n - 3)) ∧
    fact n ∣ shiftProd 7 (n - 3) ∧ fact n ∣ shiftProd 8 (n - 4) ∧ Nat.gcd 7 (fact n) = 7 := by
  have hd4 : fact n ∣ shiftProd 4 (n - 2) :=
    (all_step_reciprocal_factorial_duality (n := n) (r := 2) (s := 1) (by omega)).2
      ⟨420 * q + 309, by simp [fact, shiftProd]; omega⟩
  have hno5 : ¬ (fact n ∣ shiftProd 5 (n - 3)) := by
    rw [all_step_reciprocal_factorial_duality (n := n) (r := 3) (s := 1) (by omega)]
    rintro ⟨c, hc⟩; simp [fact, shiftProd] at hc; omega
  have hno6 : ¬ (fact n ∣ shiftProd 6 (n - 3)) := by
    rw [all_step_reciprocal_factorial_duality (n := n) (r := 3) (s := 2) (by omega)]
    rintro ⟨c, hc⟩
    have hf5 : fact (3 + 2) = 120 := rfl
    rw [hf5] at hc; simp only [shiftProd, Nat.mul_one] at hc
    have hm : ((n + 1) * (n + 1 + 1)) % 4 = (120 * c) % 4 := congrArg (· % 4) hc
    have hm1 : (n + 1) % 4 = 2 := by omega
    have hm2 : (n + 1 + 1) % 4 = 3 := by omega
    have hm3 : (120 * c) % 4 = 0 := by omega
    rw [Nat.mul_mod, hm1, hm2, hm3] at hm; omega
  have hprod3 : shiftProd (n + 1) 3 = 5040 * ((140 * q + 103) * ((72 * q + 53) * (315 * q + 232))) := by
    simp only [shiftProd, Nat.mul_one]
    have e1 : n + 1 = 18 * (140 * q + 103) := by omega
    have e2 : n + 1 + 1 = 35 * (72 * q + 53) := by omega
    have e3 : n + 1 + 1 + 1 = 8 * (315 * q + 232) := by omega
    rw [e3, e2, e1]
    have hmul : ∀ (x y z : Nat), (18 * x) * ((35 * y) * (8 * z)) = 5040 * (x * (y * z)) := by
      intro x y z
      calc (18 * x) * ((35 * y) * (8 * z)) = 18 * (35 * (8 * (x * (y * z)))) := by
            ac_rfl
        _ = (18 * (35 * 8)) * (x * (y * z)) := by rw [← Nat.mul_assoc 35 8, ← Nat.mul_assoc 18 (35 * 8)]
        _ = 5040 * (x * (y * z)) := rfl
    exact hmul _ _ _
  have hd7 : fact n ∣ shiftProd 7 (n - 3) :=
    (all_step_reciprocal_factorial_duality (n := n) (r := 3) (s := 3) (by omega)).2
      ⟨7 * ((140 * q + 103) * ((72 * q + 53) * (315 * q + 232))), by
        rw [hprod3]; change 5040 * _ = 720 * (7 * _); rw [← Nat.mul_assoc 720 7]⟩
  have hd8 : fact n ∣ shiftProd 8 (n - 4) :=
    (all_step_reciprocal_factorial_duality (n := n) (r := 4) (s := 3) (by omega)).2
      ⟨(140 * q + 103) * ((72 * q + 53) * (315 * q + 232)), by rw [hprod3]; rfl⟩
  exact ⟨hd4, hno5, hno6, hd7, hd8, Nat.gcd_eq_left (dvd_fact (by omega) (by omega))⟩
theorem descFact_eq_zero_of_lt : ∀ (n k : Nat), n < k → descFact n k = 0
  | 0, k + 1, _ => by simp [descFact]
  | n + 1, k + 1, hlt => by
      simp only [descFact, Nat.add_sub_cancel]; rw [descFact_eq_zero_of_lt n k (by omega), Nat.mul_zero]
theorem erdos396_descFactorial_zero_self_healing {n k cb : Nat}
    (hcb : 0 < cb) (hdvd : descFact n (k + 1) ∣ cb) : k < n := by
  by_cases hgt : k < n
  · exact hgt
  · have hz := descFact_eq_zero_of_lt n (k + 1) (by omega)
    rw [hz] at hdvd; obtain ⟨q, hq⟩ := hdvd; simp at hq; omega
end Erdos394AllStepAnd396Core
