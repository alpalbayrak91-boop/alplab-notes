/- Erdos394CoreShiftDivisorCore.lean: Pure-Init (0 imports/sorry/decide) Frohman Core for Erdos #394
   Sources: starfleet/erdos-394 (~21185 lines, FirstQuestion.lean & DenseHierarchyLittleO.lean)
   + miraleung/erdos-394-hall-conjecture (HallDisproof.lean) + Gate-3 factorial_gap_conjecture. -/
namespace Erdos394Core
def shiftProd (m : Nat) : Nat → Nat | 0 => 1 | k + 1 => shiftProd m k * (m + k)
def fact : Nat → Nat | 0 => 1 | n + 1 => fact n * (n + 1)
def IsMinShift (k n v : Nat) : Prop :=
  0 < v ∧ n ∣ shiftProd v k ∧ ∀ m, 0 < m → m < v → ¬ n ∣ shiftProd m k
def sumFn (f : Nat → Nat) : Nat → Nat | 0 => 0 | n + 1 => sumFn f n + f n
theorem shiftProd_two (m : Nat) : shiftProd m 2 = m * (m + 1) := by
  dsimp [shiftProd]; rw [Nat.one_mul]
theorem coprime_self_succ (m : Nat) : Nat.Coprime m (m + 1) := by
  rw [Nat.Coprime, Nat.gcd_self_add_right, Nat.gcd_one_right]
theorem dvd_shiftProd_two_of_bezout_split (n m a d r s : Nat)
    (hn : n = a * d) (hm : m = a * r) (hbez : m + 1 = d * s) : n ∣ shiftProd m 2 := by
  rw [shiftProd_two, hn, hbez, hm]
  exact ⟨r * s, by rw [show a * d * (r * s) = a * r * (d * s) by ac_rfl]⟩
theorem bezout_split_of_dvd_shiftProd_two (n m : Nat) (hdvd : n ∣ shiftProd m 2) :
    ∃ a d r s, n = a * d ∧ Nat.Coprime a d ∧ m = a * r ∧ m + 1 = d * s := by
  rw [shiftProd_two] at hdvd
  let a := Nat.gcd n m; let q := n / a
  have ha_n : a ∣ n := Nat.gcd_dvd_left n m; have ha_m : a ∣ m := Nat.gcd_dvd_right n m
  by_cases ha0 : a = 0
  · have hn0 : n = 0 := by rcases ha_n with ⟨k, hk⟩; rw [ha0, Nat.zero_mul] at hk; exact hk
    have hm0 : m = 0 := by rcases ha_m with ⟨k, hk⟩; rw [ha0, Nat.zero_mul] at hk; exact hk
    exact ⟨0, 1, 0, 1, by omega, by simp [Nat.Coprime], by omega, by omega⟩
  · have hapos : 0 < a := Nat.pos_of_ne_zero ha0
    have hnq : n = a * q := (Nat.mul_div_cancel' ha_n).symm
    have hcop_qm : Nat.Coprime q (m / a) := by
      have hg := Nat.gcd_div ha_n ha_m; rw [show Nat.gcd n m / a = 1 from Nat.div_self hapos] at hg; exact hg
    rcases ha_m with ⟨r, hr⟩
    rw [show m / a = r by rw [hr, Nat.mul_div_right r hapos]] at hcop_qm
    have hqdvd : q ∣ r * (m + 1) := by
      rcases hdvd with ⟨t, ht⟩
      have h1 : a * (r * (m + 1)) = a * (q * t) := by
        calc a * (r * (m + 1)) = (a * r) * (m + 1) := by ac_rfl
          _ = m * (m + 1) := by rw [← hr]
          _ = n * t := ht
          _ = a * (q * t) := by rw [hnq, Nat.mul_assoc]
      exact ⟨t, Nat.eq_of_mul_eq_mul_left hapos h1⟩
    rcases hcop_qm.dvd_of_dvd_mul_left hqdvd with ⟨s, hs⟩
    have hcop_aq : Nat.Coprime a q := by
      rw [Nat.Coprime]
      have hgm : Nat.gcd a q ∣ m := by rw [hr]; exact Nat.dvd_trans (Nat.gcd_dvd_left a q) (Nat.dvd_mul_right a r)
      have hgs : Nat.gcd a q ∣ m + 1 := by rw [hs]; exact Nat.dvd_trans (Nat.gcd_dvd_right a q) (Nat.dvd_mul_right q s)
      exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hgm).mp hgs)
    exact ⟨a, q, r, s, hnq, hcop_aq, hr, hs⟩
theorem non_unitary_split_bezout_impossible_knockout (a d p r s : Nat)
    (hp : 2 ≤ p) (hpa : p ∣ a) (hpd : p ∣ d) (hbez : a * r + 1 = d * s) : False := by
  have h1 : p ∣ a * r := Nat.dvd_trans hpa (Nat.dvd_mul_right a r)
  have h2 : p ∣ d * s := Nat.dvd_trans hpd (Nat.dvd_mul_right d s)
  rw [← hbez] at h2
  have hle : p ≤ 1 := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right h1).mp h2)
  omega
theorem sumFn_le_of_le_one (bad : Nat → Nat) : ∀ j, (∀ i < j, bad i ≤ 1) → sumFn bad j ≤ j
  | 0, _ => by simp [sumFn]
  | j + 1, hj => by
      have h1 := sumFn_le_of_le_one bad j (fun i hi => hj i (by omega))
      have h2 := hj j (by omega); dsimp [sumFn]; omega
theorem tilted_slice_sum_lower_bound (t2 bad : Nat → Nat) (M T : Nat)
    (hpoint : ∀ i < M, bad i = 0 → T ≤ t2 i) (hbad_le : ∀ i < M, bad i ≤ 1) :
    (M - sumFn bad M) * T ≤ sumFn t2 M := by
  induction M with
  | zero => simp [sumFn]
  | succ k ih =>
      have ih' := ih (fun i hi => hpoint i (by omega)) (fun i hi => hbad_le i (by omega))
      have hbk := hbad_le k (by omega); dsimp [sumFn]
      by_cases h0 : bad k = 0
      · have htk : T ≤ t2 k := hpoint k (by omega) h0
        have hle := sumFn_le_of_le_one bad k (fun i hi => hbad_le i (by omega))
        rw [h0, show k + 1 - (sumFn bad k + 0) = (k - sumFn bad k) + 1 by omega, Nat.add_one_mul]; omega
      · rw [show bad k = 1 by omega, show k + 1 - (sumFn bad k + 1) = k - sumFn bad k by omega]; omega
theorem euler_gap_exponent_identity (K : Nat) :
    K * (2 * K + 1) + 2 * (K + 1) = (K + 1) * (2 * K + 1) + 1 := by
  rw [Nat.mul_add K (2 * K) 1, Nat.add_mul K 1 (2 * K + 1), Nat.mul_add K (2 * K) 1]; omega
theorem euler_gap_homogeneous_power_gain (K A B D E : Nat)
    (hNum : A ^ (K + 1) ≤ B ^ K * D) (hDen : D ^ (2 * K + 3) ≤ B ^ 2 * E ^ (2 * K + 1)) :
    (A ^ ((K + 1) * (2 * K + 1))) * (D ^ ((2 * K + 3) * (K + 1))) ≤
      (B ^ ((K + 1) * (2 * K + 1) + 1)) * (E ^ ((K + 1) * (2 * K + 1))) * (D ^ (2 * K + 1)) := by
  have hm := Nat.mul_le_mul (Nat.pow_le_pow_left hNum (2 * K + 1)) (Nat.pow_le_pow_left hDen (K + 1))
  rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
    ← Nat.pow_mul, show (2 * K + 1) * (K + 1) = (K + 1) * (2 * K + 1) by ac_rfl] at hm
  have heq : (B ^ (K * (2 * K + 1)) * D ^ (2 * K + 1)) * (B ^ (2 * (K + 1)) * E ^ ((K + 1) * (2 * K + 1))) =
      B ^ (K * (2 * K + 1) + 2 * (K + 1)) * E ^ ((K + 1) * (2 * K + 1)) * D ^ (2 * K + 1) := by
    calc (B ^ (K * (2 * K + 1)) * D ^ (2 * K + 1)) * (B ^ (2 * (K + 1)) * E ^ ((K + 1) * (2 * K + 1)))
      _ = (B ^ (K * (2 * K + 1)) * B ^ (2 * (K + 1))) * E ^ ((K + 1) * (2 * K + 1)) * D ^ (2 * K + 1) := by ac_rfl
      _ = B ^ (K * (2 * K + 1) + 2 * (K + 1)) * E ^ ((K + 1) * (2 * K + 1)) * D ^ (2 * K + 1) := by rw [← Nat.pow_add]
  rw [heq, euler_gap_exponent_identity] at hm; exact hm
theorem shiftProd_pos (m : Nat) (hm : 0 < m) : ∀ k, 0 < shiftProd m k
  | 0 => by simp [shiftProd]
  | k + 1 => Nat.mul_pos (shiftProd_pos m hm k) (by omega)
theorem shiftProd_mono_left {a b : Nat} (hab : a ≤ b) : ∀ k, shiftProd a k ≤ shiftProd b k
  | 0 => by simp [shiftProd]
  | k + 1 => Nat.mul_le_mul (shiftProd_mono_left hab k) (by omega)
theorem shiftProd_step_left (m : Nat) : ∀ k, (m + k) * shiftProd m k = m * shiftProd (m + 1) k
  | 0 => by simp [shiftProd]
  | k + 1 => by
      dsimp [shiftProd]
      calc (m + (k + 1)) * (shiftProd m k * (m + k))
        _ = (m + (k + 1)) * ((m + k) * shiftProd m k) := by ac_rfl
        _ = (m + (k + 1)) * (m * shiftProd (m + 1) k) := by rw [shiftProd_step_left m k]
        _ = m * (shiftProd (m + 1) k * (m + 1 + k)) := by rw [show m + (k + 1) = m + 1 + k by omega]; ac_rfl
theorem shiftProd_one_eq_fact : ∀ n, shiftProd 1 n = fact n
  | 0 => rfl
  | n + 1 => by dsimp [shiftProd, fact]; rw [shiftProd_one_eq_fact n, show 1 + n = n + 1 by omega]
theorem shiftProd_two_eq_fact : ∀ k, shiftProd 2 k = fact (k + 1)
  | 0 => rfl
  | k + 1 => by dsimp [shiftProd]; rw [shiftProd_two_eq_fact k, show 2 + k = (k + 1) + 1 by omega]; rfl
theorem shiftProd_three_two_eq_fact : ∀ k, 2 * shiftProd 3 k = fact (k + 2)
  | 0 => rfl
  | k + 1 => by dsimp [shiftProd]; rw [← Nat.mul_assoc, shiftProd_three_two_eq_fact k, show 3 + k = (k + 2) + 1 by omega]; rfl
theorem fact_pos : ∀ n, 0 < fact n | 0 => by simp [fact] | n + 1 => Nat.mul_pos (fact_pos n) (by omega)
theorem t_n_fact_eq_one (n : Nat) : IsMinShift n (fact n) 1 :=
  ⟨by omega, by rw [shiftProd_one_eq_fact]; exact Nat.dvd_refl _, fun _ _ _ => by omega⟩
theorem t_pred_fact_eq_two (k : Nat) (hk : 1 ≤ k) : IsMinShift k (fact (k + 1)) 2 := by
  refine ⟨by omega, by rw [shiftProd_two_eq_fact]; exact Nat.dvd_refl _, fun m hm hlt hdvd => ?_⟩
  have hm1 : m = 1 := by omega
  subst hm1; rw [shiftProd_one_eq_fact] at hdvd
  have hle := Nat.le_of_dvd (fact_pos k) hdvd; dsimp [fact] at hle
  have hgt : fact k * 1 < fact k * (k + 1) := Nat.mul_lt_mul_of_pos_left (by omega) (fact_pos k)
  omega
theorem factorial_gap_fails_at_k_eq_n_knockout (k : Nat) (hk : 1 ≤ k) :
    IsMinShift (k + 1) (fact (k + 1)) 1 ∧ IsMinShift k (fact (k + 1)) 2 ∧ ¬ (1 < 2 - 1) :=
  ⟨t_n_fact_eq_one (k + 1), t_pred_fact_eq_two k hk, by omega⟩
theorem factorial_gap_top_step_all_ge_four (k m : Nat) (hm : 0 < m)
    (hdvd : fact (k + 2) ∣ shiftProd m k) : 4 ≤ m := by
  apply Classical.byContradiction; intro hlt
  have h2 : 2 * shiftProd m k ≤ fact (k + 2) := by
    rw [← shiftProd_three_two_eq_fact k]; exact Nat.mul_le_mul_left 2 (shiftProd_mono_left (by omega : m ≤ 3) k)
  have hge : fact (k + 2) ≤ shiftProd m k := Nat.le_of_dvd (shiftProd_pos m hm k) hdvd
  have hpos : 0 < shiftProd m k := shiftProd_pos m hm k
  omega
end Erdos394Core
