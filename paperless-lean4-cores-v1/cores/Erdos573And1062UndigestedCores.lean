/- Erdos573And1062UndigestedCores.lean: Pure-Init (<= 150 lines, 0 imports/sorry/axiom/decide)
   1. Erdos #573 (PALOMAR-2026-12-08-000010, miraleung/formal-conjectures-proofs/erdos-573,
      Ghuffy1/erdos-573, Hexagon 2611.00749v1; cf. Z. L. Nagy arXiv:2612.27630): GF(659^(h+1))
      order-47 subgroup M = <568>, trace-sum pair count |{(i,j) in {1..7}^2 : i+j <= 10}| = 39,
      object-level reciprocal C_3 / C_4 obstructions, and 39 -> 38 single-pair razor knockout.
   2. Erdos #1062 Part (ii) (PALOMAR-2026-12-11-000004, miraleung/.../erdos-1062, Hexagon
      2611.00774v1; Part (i) D. Davis arXiv:2604.17613): {2^a * 3^b} injectivity, row/column
      NoThreeFork bounds, upper-quadrant blocking (2*(r1+2*r2) <= 2*h+w, S42={3,4,6,8} at (4,2)),
      and disjoint 5x anchor collision on B = (n/16, 5n/64]. -/
namespace Erdos573And1062UndigestedCores
def powMod (b : Nat) : Nat → Nat → Nat | 0, m => 1 % m | k + 1, m => (powMod b k m * b) % m
def countRowLe (i : Nat) : Nat → Nat → Nat
  | 0, _ => 0 | j + 1, cap => countRowLe i j cap + (if (i + 1) + (j + 1) ≤ cap then 1 else 0)
def countPairsLe : Nat → Nat → Nat → Nat
  | 0, _, _ => 0 | i + 1, nJ, cap => countPairsLe i nJ cap + countRowLe i nJ cap
def erdos573EdgeCoeff (pairs : Nat) : Nat := 2 * (7 * 47) * (659 - 10) + 47 * pairs
theorem erdos573_gf659_order47_and_trace_pair_counts :
    powMod 568 1 659 = 568 ∧ powMod 568 47 659 = 1 ∧ 659 - 1 = 14 * 47 ∧
    7 * 47 + 7 * 47 + (659 - 10) = 1307 ∧ countPairsLe 7 7 10 = 39 ∧ countPairsLe 7 7 11 = 43 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem erdos573_no_triangle_reciprocal_obstruction {x y z a b c mu v w : Int}
    (hyx : y - x = a * b) (hzx : z - x = a * c) (hzy : z - y = mu * b * c)
    (hbv : mu * b * v = 1) (hcw : mu * c * w = -1) : a * (v + w) = 1 := by
  have hdiff : a * c - a * b = mu * b * c := by omega
  have h1 : (a * c - a * b) * (mu * v * w) = a * v * (mu * c * w) - a * w * (mu * b * v) := by
    rw [Int.sub_mul]
    rw [show (a * c) * (mu * v * w) = (a * v) * (mu * c * w) by ac_rfl,
        show (a * b) * (mu * v * w) = (a * w) * (mu * b * v) by ac_rfl]
  have h2 : (mu * b * c) * (mu * v * w) = (mu * b * v) * (mu * c * w) := by ac_rfl
  rw [hdiff, h2, hbv, hcw] at h1; rw [Int.mul_add]; omega
theorem erdos573_no_c4_mixed_neighbor_obstruction {a mu c w : Int}
    (ha : a = -(mu * c)) (hcw : mu * c * w = -1) : a * w = 1 := by
  rw [ha, Int.neg_mul, hcw]; omega
theorem erdos573_c3c4_free_asymptotic_excess_and_single_pair_knockout :
    erdos573EdgeCoeff (countPairsLe 7 7 10) = 428875 ∧
    (∀ r : Nat, 659 ≤ r → 428874 * (r * r) ≤ 428875 * (r * r) - 658 * r) ∧
    100001 * 100001 * (1307 * 1307 * 1307 * 659) < 80000000000 * (428874 * 428874) ∧
    erdos573EdgeCoeff 38 = 428828 ∧ 8 * (428828 * 428828) < 1307 * 1307 * 1307 * 659 := by
  refine ⟨rfl, fun r hr => ?_, by omega, rfl, by omega⟩
  have h1 : 658 * r ≤ r * r := Nat.mul_le_mul_right r (by omega); omega

def NoThreeFork (S : Nat → Prop) : Prop :=
  ∀ a u v : Nat, S a → S u → S v → a < u → u < v → a ∣ u → a ∣ v → False
def gridVal (a b : Nat) : Nat := 2 ^ a * 3 ^ b
def InGridBox (w h x : Nat) : Prop := ∃ a b : Nat, a < w ∧ b < h ∧ x = gridVal a b
def S42 (x : Nat) : Prop := x = 3 ∨ x = 4 ∨ x = 6 ∨ x = 8
theorem pow_pos_base (p : Nat) (hp : 2 ≤ p) (k : Nat) : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
theorem pow_strictMono_base (p : Nat) (hp : 2 ≤ p) : ∀ {k1 k2 : Nat}, k1 < k2 → p ^ k1 < p ^ k2
  | k1, 0, h => absurd h (by omega)
  | k1, k2 + 1, h => by
      have hp1 := pow_pos_base p hp k1; have hp2 := pow_pos_base p hp k2
      by_cases heq : k1 = k2
      · subst heq; rw [Nat.pow_succ]
        have hlt : p ^ k1 * 1 < p ^ k1 * p := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        rw [Nat.mul_one] at hlt; exact hlt
      · have ih := pow_strictMono_base p hp (show k1 < k2 by omega)
        have hle : p ^ k2 * 1 ≤ p ^ k2 * p := Nat.mul_le_mul_left (p ^ k2) (by omega)
        rw [Nat.mul_one] at hle; rw [Nat.pow_succ]; omega
theorem pow3_odd : ∀ b : Nat, (3 ^ b) % 2 = 1
  | 0 => rfl | b + 1 => by rw [Nat.pow_succ, Nat.mul_mod, pow3_odd b]
theorem gridVal_inj : ∀ {a1 b1 a2 b2 : Nat}, gridVal a1 b1 = gridVal a2 b2 → a1 = a2 ∧ b1 = b2
  | 0, b1, 0, b2, h => by
      dsimp [gridVal] at h; simp only [Nat.one_mul] at h; refine ⟨rfl, ?_⟩
      by_cases hlt : b1 < b2; · exfalso; have := pow_strictMono_base 3 (by omega) hlt; omega
      · by_cases hgt : b2 < b1; · exfalso; have := pow_strictMono_base 3 (by omega) hgt; omega
        · omega
  | 0, b1, a2 + 1, b2, h => by
      dsimp [gridVal] at h; rw [Nat.one_mul, Nat.pow_succ] at h
      have hm := congrArg (· % 2) h
      have hr : (2 ^ a2 * 2 * 3 ^ b2) % 2 = 0 := by
        rw [show 2 ^ a2 * 2 * 3 ^ b2 = 2 * (2 ^ a2 * 3 ^ b2) by ac_rfl, Nat.mul_mod_right]
      rw [pow3_odd b1, hr] at hm; omega
  | a1 + 1, b1, 0, b2, h => by
      have sym := gridVal_inj (a1 := 0) (b1 := b2) (a2 := a1 + 1) (b2 := b1) h.symm
      exact ⟨sym.1.symm, sym.2.symm⟩
  | a1 + 1, b1, a2 + 1, b2, h => by
      dsimp [gridVal] at h; rw [Nat.pow_succ, Nat.pow_succ] at h
      have h2 : 2 * (2 ^ a1 * 3 ^ b1) = 2 * (2 ^ a2 * 3 ^ b2) := by
        calc 2 * (2 ^ a1 * 3 ^ b1) = 2 ^ a1 * 2 * 3 ^ b1 := by ac_rfl
          _ = 2 ^ a2 * 2 * 3 ^ b2 := h
          _ = 2 * (2 ^ a2 * 3 ^ b2) := by ac_rfl
      rcases gridVal_inj (Nat.eq_of_mul_eq_mul_left (by omega) h2) with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
theorem gridVal_dvd {a1 b1 a2 b2 : Nat} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    gridVal a1 b1 ∣ gridVal a2 b2 := by
  refine ⟨2 ^ (a2 - a1) * 3 ^ (b2 - b1), ?_⟩; dsimp [gridVal]
  calc 2 ^ a2 * 3 ^ b2 = (2 ^ a1 * 2 ^ (a2 - a1)) * (3 ^ b1 * 3 ^ (b2 - b1)) := by
        rw [← Nat.pow_add, ← Nat.pow_add, show a1 + (a2 - a1) = a2 by omega, show b1 + (b2 - b1) = b2 by omega]
    _ = (2 ^ a1 * 3 ^ b1) * (2 ^ (a2 - a1) * 3 ^ (b2 - b1)) := by ac_rfl
theorem erdos1062_row_col_at_most_two_and_upper_quadrant_block {S : Nat → Prop} (hFork : NoThreeFork S) :
    (∀ a b1 b2 b3, b1 < b2 → b2 < b3 → ¬ (S (gridVal a b1) ∧ S (gridVal a b2) ∧ S (gridVal a b3))) ∧
    (∀ b a1 a2 a3, a1 < a2 → a2 < a3 → ¬ (S (gridVal a1 b) ∧ S (gridVal a2 b) ∧ S (gridVal a3 b))) ∧
    (∀ a1 a2 b b' a', a1 < a2 → b < b' → a1 ≤ a' →
      ¬ (S (gridVal a1 b) ∧ S (gridVal a2 b) ∧ S (gridVal a' b'))) := by
  refine ⟨fun a b1 b2 b3 h12 h23 ⟨s1, s2, s3⟩ =>
      hFork _ _ _ s1 s2 s3
        (Nat.mul_lt_mul_of_pos_left (pow_strictMono_base 3 (by omega) h12) (pow_pos_base 2 (by omega) a))
        (Nat.mul_lt_mul_of_pos_left (pow_strictMono_base 3 (by omega) h23) (pow_pos_base 2 (by omega) a))
        (gridVal_dvd (Nat.le_refl a) (Nat.le_of_lt h12))
        (gridVal_dvd (Nat.le_refl a) (Nat.le_of_lt (Nat.lt_trans h12 h23))),
    fun b a1 a2 a3 h12 h23 ⟨s1, s2, s3⟩ =>
      hFork _ _ _ s1 s2 s3
        (Nat.mul_lt_mul_of_pos_right (pow_strictMono_base 2 (by omega) h12) (pow_pos_base 3 (by omega) b))
        (Nat.mul_lt_mul_of_pos_right (pow_strictMono_base 2 (by omega) h23) (pow_pos_base 3 (by omega) b))
        (gridVal_dvd (Nat.le_of_lt h12) (Nat.le_refl b))
        (gridVal_dvd (Nat.le_of_lt (Nat.lt_trans h12 h23)) (Nat.le_refl b)), ?_⟩
  rintro a1 a2 b b' a' ha12 hbb' ha' ⟨s1, s2, s3⟩
  have hlt_row : gridVal a1 b < gridVal a2 b :=
    Nat.mul_lt_mul_of_pos_right (pow_strictMono_base 2 (by omega) ha12) (pow_pos_base 3 (by omega) b)
  have hlt_up : gridVal a1 b < gridVal a' b' := by
    have h1 : 2 ^ a1 ≤ 2 ^ a' := by
      by_cases he : a1 = a'; · subst he; exact Nat.le_refl _
      · exact Nat.le_of_lt (pow_strictMono_base 2 (by omega) (by omega))
    calc 2 ^ a1 * 3 ^ b ≤ 2 ^ a' * 3 ^ b := Nat.mul_le_mul_right _ h1
      _ < 2 ^ a' * 3 ^ b' := Nat.mul_lt_mul_of_pos_left (pow_strictMono_base 3 (by omega) hbb') (pow_pos_base 2 (by omega) a')
  have hd1 := gridVal_dvd (Nat.le_of_lt ha12) (Nat.le_refl b)
  have hd2 := gridVal_dvd ha' (Nat.le_of_lt hbb')
  by_cases hcmp : gridVal a2 b < gridVal a' b'
  · exact hFork _ _ _ s1 s2 s3 hlt_row hcmp hd1 hd2
  · by_cases heq : gridVal a2 b = gridVal a' b'
    · have hb_eq := (gridVal_inj heq).2; omega
    · exact hFork _ _ _ s1 s3 s2 hlt_up (by omega) hd2 hd1
theorem erdos1062_grid_box_two_thirds_and_w4_h2_witness :
    (∀ w h r0 r1 r2 : Nat, r0 + r1 + r2 = h → 2 * r2 ≤ w →
      2 * (r1 + 2 * r2) ≤ 2 * h + w ∧ (w % 2 = 1 → 2 * (r1 + 2 * r2) + 1 ≤ 2 * h + w) ∧
      (2 * (r1 + 2 * r2) = 2 * h + w ↔ r0 = 0 ∧ 2 * r2 = w)) ∧
    ((∀ x, S42 x → InGridBox 4 2 x) ∧ NoThreeFork S42 ∧ 2 * 4 = 2 * 2 + 4) := by
  refine ⟨fun _ _ _ _ _ _ _ => ⟨by omega, fun _ => by omega, ⟨fun _ => by omega, fun _ => by omega⟩⟩, ?_, ?_, by omega⟩
  · intro x hx; rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨0, 1, by omega, by omega, rfl⟩
    · exact ⟨2, 0, by omega, by omega, rfl⟩
    · exact ⟨1, 1, by omega, by omega, rfl⟩
    · exact ⟨3, 0, by omega, by omega, rfl⟩
  · intro a u v ha hu hv _ _ ⟨_, _⟩ ⟨_, _⟩
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl | rfl <;>
    rcases hv with rfl | rfl | rfl | rfl <;> omega
theorem erdos1062_fivefold_anchor_collision_and_wide_window_knockout :
    (∀ (S : Nat → Prop) (b3 : Nat), NoThreeFork S → 0 < b3 → ¬ (S (2 * b3) ∧ S (4 * b3) ∧ S (10 * b3))) ∧
    (∀ n x : Nat, 4 * n < 64 * x → 64 * x ≤ 5 * n →
      ¬ (4 * n < 64 * (5 * x) ∧ 64 * (5 * x) ≤ 5 * n) ∧ 64 * (5 * x) ≤ 64 * n) ∧
    (∃ n x : Nat, 0 < n ∧ (4 * n < 64 * x ∧ 64 * x ≤ 16 * n) ∧ (4 * n < 64 * (3 * x) ∧ 64 * (3 * x) ≤ 16 * n)) :=
  ⟨fun S b3 hF _ ⟨h1, h2, h5⟩ =>
    hF (2 * b3) (4 * b3) (10 * b3) h1 h2 h5 (by omega) (by omega) ⟨2, by omega⟩ ⟨5, by omega⟩,
   fun _ _ _ _ => by omega, ⟨64, 5, by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩
end Erdos573And1062UndigestedCores
