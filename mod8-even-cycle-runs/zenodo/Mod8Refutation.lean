/-!
Pure-Init Lean 4 arithmetic verification module for consecutive even cycle runs in 3-connected cubic graphs:
1. Theorem R1 (arithmetic threshold): Petersen iterated 3-sum refutation of r(n) >= floor(n/6) + 1 for all k >= 10.
2. Theorem R2 (arithmetic threshold): Georges-Kelmans bipartite iterated 3-sum refutation of r_b(n) >= floor(n/4) + 1 for all k >= 17.
3. Theorem T1 (Lemma 1.6): Universal run-length inequality 3*(2k) <= 2*(sum a + k - 1) + 3*(b + u + u_int).
4. Theorem T3: Cubic parity lemma (3a != 3b + 2) and Bowtie counterexample to the cycle-space coset argument.
Scope: Arithmetic thresholds, Lemma 1.6, and T3 parity/Bowtie only; 3-sum graph construction and seed graphs are proved classically and verified in Python/C++.
Zero Mathlib, zero sorry, zero native_decide.
-/

namespace Mod8Refutation

/-! ### 1. Theorem R1: Petersen Iterated 3-Sum Refutation (k >= 10) -/

def nPetersen (k : Nat) : Nat := 10 * 9 ^ (k - 1)
def cPetersen (k : Nat) : Nat := 9 * 8 ^ (k - 1)

theorem petersen_core_shift (d : Nat) : 27 * 8 ^ (9 + d) < 10 * 9 ^ (9 + d) := by
  induction d with
  | zero => decide
  | succ j ih =>
    have h1 : 27 * 8 ^ (9 + (j + 1)) = (27 * 8 ^ (9 + j)) * 8 := by
      rw [Nat.add_succ, Nat.pow_succ, ← Nat.mul_assoc]
    have h2 : 10 * 9 ^ (9 + (j + 1)) = (10 * 9 ^ (9 + j)) * 9 := by
      rw [Nat.add_succ, Nat.pow_succ, ← Nat.mul_assoc]
    omega

theorem r1_petersen_refutes_linear (k : Nat) (hk : 10 ≤ k) :
    cPetersen k / 2 - 1 < nPetersen k / 6 + 1 := by
  have hrew : k - 1 = 9 + (k - 10) := by omega
  have hcore := petersen_core_shift (k - 10)
  rw [← hrew] at hcore
  unfold cPetersen nPetersen
  omega

theorem r1_petersen_k9_not_yet :
    ¬ (cPetersen 9 / 2 - 1 < nPetersen 9 / 6 + 1) := by
  decide

/-! ### 2. Theorem R2: Georges-Kelmans Bipartite Iterated 3-Sum Refutation (k >= 17) -/

def nGeorges (k : Nat) : Nat := 50 * 49 ^ (k - 1)
def cGeorges (k : Nat) : Nat := 48 * 47 ^ (k - 1)

theorem georges_base_16 : 48 * 47 ^ 16 < 25 * 49 ^ 16 := by
  have h4 : 47 ^ 4 * 118 < 49 ^ 4 * 100 := by decide
  have h8 : 47 ^ 8 * 13924 < 49 ^ 8 * 10000 := by
    have hm := Nat.mul_lt_mul_of_lt_of_lt h4 h4
    have hl : (47 ^ 4 * 118) * (47 ^ 4 * 118) = 47 ^ 8 * 13924 := by
      have hp : 47 ^ 4 * 47 ^ 4 = 47 ^ 8 := by rw [← Nat.pow_add]
      calc (47 ^ 4 * 118) * (47 ^ 4 * 118)
          = (47 ^ 4 * 47 ^ 4) * (118 * 118) := by ac_rfl
        _ = 47 ^ 8 * 13924 := by rw [hp]
    have hr : (49 ^ 4 * 100) * (49 ^ 4 * 100) = 49 ^ 8 * 10000 := by
      have hp : 49 ^ 4 * 49 ^ 4 = 49 ^ 8 := by rw [← Nat.pow_add]
      calc (49 ^ 4 * 100) * (49 ^ 4 * 100)
          = (49 ^ 4 * 49 ^ 4) * (100 * 100) := by ac_rfl
        _ = 49 ^ 8 * 10000 := by rw [hp]
    rw [hl, hr] at hm
    exact hm
  have h8' : 47 ^ 8 * 139 < 49 ^ 8 * 100 := by omega
  have h16 : 47 ^ 16 * 19321 < 49 ^ 16 * 10000 := by
    have hm := Nat.mul_lt_mul_of_lt_of_lt h8' h8'
    have hl : (47 ^ 8 * 139) * (47 ^ 8 * 139) = 47 ^ 16 * 19321 := by
      have hp : 47 ^ 8 * 47 ^ 8 = 47 ^ 16 := by rw [← Nat.pow_add]
      calc (47 ^ 8 * 139) * (47 ^ 8 * 139)
          = (47 ^ 8 * 47 ^ 8) * (139 * 139) := by ac_rfl
        _ = 47 ^ 16 * 19321 := by rw [hp]
    have hr : (49 ^ 8 * 100) * (49 ^ 8 * 100) = 49 ^ 16 * 10000 := by
      have hp : 49 ^ 8 * 49 ^ 8 = 49 ^ 16 := by rw [← Nat.pow_add]
      calc (49 ^ 8 * 100) * (49 ^ 8 * 100)
          = (49 ^ 8 * 49 ^ 8) * (100 * 100) := by ac_rfl
        _ = 49 ^ 16 * 10000 := by rw [hp]
    rw [hl, hr] at hm
    exact hm
  omega

theorem georges_core_shift (d : Nat) : 48 * 47 ^ (16 + d) < 25 * 49 ^ (16 + d) := by
  induction d with
  | zero => exact georges_base_16
  | succ j ih =>
    have h1 : 48 * 47 ^ (16 + (j + 1)) = (48 * 47 ^ (16 + j)) * 47 := by
      rw [Nat.add_succ, Nat.pow_succ, ← Nat.mul_assoc]
    have h2 : 25 * 49 ^ (16 + (j + 1)) = (25 * 49 ^ (16 + j)) * 49 := by
      rw [Nat.add_succ, Nat.pow_succ, ← Nat.mul_assoc]
    omega

theorem r2_georges_refutes_bipartite_linear (k : Nat) (hk : 17 ≤ k) :
    cGeorges k / 2 - 1 < nGeorges k / 4 + 1 := by
  have hrew : k - 1 = 16 + (k - 17) := by omega
  have hcore := georges_core_shift (k - 17)
  rw [← hrew] at hcore
  unfold cGeorges nGeorges
  omega

/-! ### 3. Theorem T1 (Lemma 1.6): Universal Run-Length Inequality -/

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

def countEq (v : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x == v then 1 else 0) + countEq v xs

def countGe2 : List Nat → Nat
  | [] => 0
  | x :: xs => (if 2 ≤ x then 1 else 0) + countGe2 xs

theorem partition_and_sum (l : List Nat) :
    countEq 0 l + countEq 1 l + countGe2 l = l.length ∧
    2 * countGe2 l + countEq 1 l ≤ listSum l := by
  induction l with
  | nil => simp [countEq, countGe2, listSum]
  | cons x xs ih =>
    simp only [countEq, countGe2, listSum, List.length_cons]
    cases x with
    | zero => simp; omega
    | succ n =>
      cases n with
      | zero => simp; omega
      | succ m =>
        simp only [beq_iff_eq]
        have hge : 2 ≤ m + 2 := by omega
        simp [hge]
        omega

theorem t1_lemma_1_6 (l : List Nat) (b u u_int k : Nat)
    (hlen : l.length = k + 1)
    (hb_eq : countEq 0 l = b)
    (hb_le : b ≤ 2)
    (hu_eq : countEq 1 l = u) :
    3 * (2 * k) ≤ 2 * (listSum l + k - 1) + 3 * (b + u + u_int) := by
  have ⟨hpart, hsum⟩ := partition_and_sum l
  omega

/-! ### 4. Theorem T3: Cubic Parity Contradiction & Bowtie Counterexample -/

theorem t3_cubic_parity_same_side (a b : Nat) : 3 * a ≠ 3 * b + 2 := by
  omega

theorem t3_cubic_parity_diff_side (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : 3 * a - 1 = 3 * b - 1) : a = b := by
  omega

def bowtieAdj (u v : Fin 5) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && b == 1) || (a == 0 && b == 2) || (a == 1 && b == 2) ||
  (a == 2 && b == 3) || (a == 2 && b == 4) || (a == 3 && b == 4)

def bowtieMinusE (u v : Fin 5) : Bool :=
  bowtieAdj u v && !((u.val == 0 && v.val == 1) || (u.val == 1 && v.val == 0))

theorem bowtie_no_even_cycle_len4 :
    ∀ v1 v2 : Fin 5,
      v1 ≠ 0 → v1 ≠ 1 → v2 ≠ 0 → v2 ≠ 1 → v1 ≠ v2 →
      ¬ (bowtieMinusE 0 v1 && bowtieMinusE v1 v2 && bowtieMinusE v2 1) := by
  decide

theorem bowtie_no_even_cycle_len6 :
    ∀ v1 v2 v3 v4 : Fin 5,
      v1 ≠ 0 → v1 ≠ 1 → v2 ≠ 0 → v2 ≠ 1 → v3 ≠ 0 → v3 ≠ 1 → v4 ≠ 0 → v4 ≠ 1 →
      v1 ≠ v2 → v1 ≠ v3 → v1 ≠ v4 → v2 ≠ v3 → v2 ≠ v4 → v3 ≠ v4 →
      ¬ (bowtieMinusE 0 v1 && bowtieMinusE v1 v2 && bowtieMinusE v2 v3 &&
         bowtieMinusE v3 v4 && bowtieMinusE v4 1) := by
  decide

end Mod8Refutation
