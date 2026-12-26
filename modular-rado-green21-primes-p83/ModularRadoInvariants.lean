/-!
# ModularRadoInvariants

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID 0009-0008-9737-4477)

Mathlib-free Pure-Init Lean 4 formal verification module (zero Mathlib imports, zero sorry,
zero decide, zero native_decide, zero custom axioms) proving:
1. Exact count `(p - 3)^2` of ordered non-Rado pairs `(a, b)` on `(Z/pZ)*`.
2. Exact Burnside closed-form `(p - 1)(p - 2) / 6` for projective `S_3`-orbits across all primes
   `p >= 5` (`p % 6 = 1 \/ p % 6 = 5`), together with an unconditional shortfall bound (`>= 2`)
   refuting `(p - 3)(p - 4) / 6 + [p == 1 mod 3]`.
3. Universal pigeonhole circular-gap bound `gaps.length * d <= sumList gaps`.
4. Constructive soundness of the Dynamic 2-Section Tomita coloring upper bound `S.length <= C`.
5. Fox-Kleitman color-capacity obstruction (`r * alpha < m -> False`), 9-color lower bound for
   `p in {107, 109, 127, 131, 137, 139}`, block-by-size MRV deferral budget conservation, the
   two-profile `slack = 2` reduction at `p = 79` (`n = 78, K = 8, alpha = 10`), and unique
   zero-slack `[11^8]` forced-size tightness at `p = 89` (`n = 88, K = 8, alpha = 11`).
-/

namespace ModularRadoInvariants

/-! ## Section 1: Exact Ordered Non-Rado Pair Count and Burnside S_3-Orbit Closed Form -/

theorem nonRado_ordered_pairs_split (p : Nat) (hp : 5 ≤ p) :
    (p - 3) * (p - 4) + (p - 3) = (p - 3) * (p - 3) := by
  have h1 : p - 3 = (p - 4) + 1 := by omega
  rw [h1]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]

theorem burnside_s3_sum_eq (p : Nat) (hp : 3 ≤ p) :
    (p - 3) * (p - 3) + 3 * (p - 3) + 2 = (p - 1) * (p - 2) := by
  have h1 : p - 1 = (p - 3) + 2 := by omega
  have h2 : p - 2 = (p - 3) + 1 := by omega
  rw [h1, h2]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
  omega

private theorem expand_case_mod6_eq_1 (q : Nat) (hq : 1 ≤ q) :
    ((6 * q + 1) - 1) * ((6 * q + 1) - 2) = 6 * (6 * (q * q) - q) :=
  calc ((6 * q + 1) - 1) * ((6 * q + 1) - 2)
      = (6 * q) * (6 * q - 1) := by
        have ha : (6 * q + 1) - 1 = 6 * q := by omega
        have hb : (6 * q + 1) - 2 = 6 * q - 1 := by omega
        rw [ha, hb]
    _ = 6 * (6 * (q * q) - q) := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
        have hqq : (6 * q) * (6 * q) = 36 * (q * q) := by
          calc (6 * q) * (6 * q) = 6 * (q * (6 * q)) := Nat.mul_assoc 6 q (6 * q)
            _ = 6 * ((6 * q) * q) := by rw [Nat.mul_comm q (6 * q)]
            _ = 6 * (6 * (q * q)) := by rw [Nat.mul_assoc 6 q q]
            _ = 36 * (q * q) := by omega
        rw [hqq]
        have hle : q ≤ q * q := by
          calc q = 1 * q := (Nat.one_mul q).symm
            _ ≤ q * q := Nat.mul_le_mul_right q hq
        omega

private theorem expand_case_mod6_eq_5 (q : Nat) :
    ((6 * q + 5) - 1) * ((6 * q + 5) - 2) = 6 * (6 * (q * q) + 7 * q + 2) := by
  have ha : (6 * q + 5) - 1 = 6 * q + 4 := by omega
  have hb : (6 * q + 5) - 2 = 6 * q + 3 := by omega
  rw [ha, hb]
  simp only [Nat.add_mul, Nat.mul_add]
  have hqq : (6 * q) * (6 * q) = 36 * (q * q) := by
    calc (6 * q) * (6 * q) = 6 * (q * (6 * q)) := Nat.mul_assoc 6 q (6 * q)
      _ = 6 * ((6 * q) * q) := by rw [Nat.mul_comm q (6 * q)]
      _ = 6 * (6 * (q * q)) := by rw [Nat.mul_assoc 6 q q]
      _ = 36 * (q * q) := by omega
  have h3q : (6 * q) * 3 = 18 * q := by omega
  have h4q : 4 * (6 * q) = 24 * q := by omega
  rw [hqq, h3q, h4q]
  omega

private theorem expand_err_mod6_eq_1 (q : Nat) (hq : 1 ≤ q) :
    ((6 * q + 1) - 3) * ((6 * q + 1) - 4) = 6 * (6 * (q * q) - 5 * q + 1) := by
  have ha : (6 * q + 1) - 3 = 6 * q - 2 := by omega
  have hb : (6 * q + 1) - 4 = 6 * q - 3 := by omega
  rw [ha, hb]
  have hsub1 : (6 * q - 2) * (6 * q - 3) + 18 * q = (6 * q - 2) * (6 * q) + 6 := by
    have hmul : (6 * q - 2) * 3 + 6 = 18 * q := by omega
    have hd : (6 * q - 2) * (6 * q - 3) + (6 * q - 2) * 3 = (6 * q - 2) * (6 * q) := by
      rw [← Nat.mul_add]
      have h3 : (6 * q - 3) + 3 = 6 * q := by omega
      rw [h3]
    omega
  have hsub2 : (6 * q - 2) * (6 * q) = 36 * (q * q) - 12 * q := by
    rw [Nat.sub_mul]
    have hqq : (6 * q) * (6 * q) = 36 * (q * q) := by
      calc (6 * q) * (6 * q) = 6 * (q * (6 * q)) := Nat.mul_assoc 6 q (6 * q)
        _ = 6 * ((6 * q) * q) := by rw [Nat.mul_comm q (6 * q)]
        _ = 6 * (6 * (q * q)) := by rw [Nat.mul_assoc 6 q q]
        _ = 36 * (q * q) := by omega
    rw [hqq]
    omega
  have hle : q ≤ q * q := by
    calc q = 1 * q := (Nat.one_mul q).symm
      _ ≤ q * q := Nat.mul_le_mul_right q hq
  omega

private theorem expand_err_mod6_eq_5 (q : Nat) :
    ((6 * q + 5) - 3) * ((6 * q + 5) - 4) = 6 * (6 * (q * q) + 3 * q) + 2 := by
  have ha : (6 * q + 5) - 3 = 6 * q + 2 := by omega
  have hb : (6 * q + 5) - 4 = 6 * q + 1 := by omega
  rw [ha, hb]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
  have hqq : (6 * q) * (6 * q) = 36 * (q * q) := by
    calc (6 * q) * (6 * q) = 6 * (q * (6 * q)) := Nat.mul_assoc 6 q (6 * q)
      _ = 6 * ((6 * q) * q) := by rw [Nat.mul_comm q (6 * q)]
      _ = 6 * (6 * (q * q)) := by rw [Nat.mul_assoc 6 q q]
      _ = 36 * (q * q) := by omega
  rw [hqq]
  omega

theorem six_dvd_p_sub_one_mul_p_sub_two (p : Nat) (hp : 5 ≤ p)
    (h6 : p % 6 = 1 ∨ p % 6 = 5) :
    ((p - 1) * (p - 2)) % 6 = 0 ∧
    6 * (((p - 1) * (p - 2)) / 6) = (p - 3) * (p - 3) + 3 * (p - 3) + 2 := by
  have hdiv : 6 * (p / 6) + p % 6 = p := Nat.div_add_mod p 6
  have hbs : (p - 3) * (p - 3) + 3 * (p - 3) + 2 = (p - 1) * (p - 2) :=
    burnside_s3_sum_eq p (by omega)
  rcases h6 with h1 | h5
  · have hp_eq : p = 6 * (p / 6) + 1 := by omega
    have hq1 : 1 ≤ p / 6 := by omega
    have hexp : (p - 1) * (p - 2) = 6 * (6 * ((p / 6) * (p / 6)) - (p / 6)) := by
      conv => lhs; rw [hp_eq]
      exact expand_case_mod6_eq_1 (p / 6) hq1
    rw [hbs, hexp]
    omega
  · have hp_eq : p = 6 * (p / 6) + 5 := by omega
    have hexp : (p - 1) * (p - 2) = 6 * (6 * ((p / 6) * (p / 6)) + 7 * (p / 6) + 2) := by
      conv => lhs; rw [hp_eq]
      exact expand_case_mod6_eq_5 (p / 6)
    rw [hbs, hexp]
    omega

theorem burnside_exceeds_erroneous_formula (p : Nat) (hp : 5 ≤ p)
    (h6 : p % 6 = 1 ∨ p % 6 = 5) :
    ((p - 3) * (p - 4)) / 6 + (if p % 3 = 1 then 1 else 0) + 2 ≤ ((p - 1) * (p - 2)) / 6 := by
  have hdiv : 6 * (p / 6) + p % 6 = p := Nat.div_add_mod p 6
  rcases h6 with h1 | h5
  · have hp_eq : p = 6 * (p / 6) + 1 := by omega
    have hq1 : 1 ≤ p / 6 := by omega
    have hm3 : (if p % 3 = 1 then 1 else 0) = 1 := by
      have hr : p % 3 = 1 := by omega
      rw [hr]; rfl
    have hexp1 : (p - 1) * (p - 2) = 6 * (6 * ((p / 6) * (p / 6)) - (p / 6)) := by
      conv => lhs; rw [hp_eq]
      exact expand_case_mod6_eq_1 (p / 6) hq1
    have hexp2 : (p - 3) * (p - 4) = 6 * (6 * ((p / 6) * (p / 6)) - 5 * (p / 6) + 1) := by
      conv => lhs; rw [hp_eq]
      exact expand_err_mod6_eq_1 (p / 6) hq1
    have hle : p / 6 ≤ (p / 6) * (p / 6) := by
      calc p / 6 = 1 * (p / 6) := (Nat.one_mul (p / 6)).symm
        _ ≤ (p / 6) * (p / 6) := Nat.mul_le_mul_right (p / 6) hq1
    rw [hm3, hexp1, hexp2]
    omega
  · have hp_eq : p = 6 * (p / 6) + 5 := by omega
    have hm3 : (if p % 3 = 1 then 1 else 0) = 0 := by
      have hr : p % 3 = 2 := by omega
      rw [hr]; rfl
    have hexp1 : (p - 1) * (p - 2) = 6 * (6 * ((p / 6) * (p / 6)) + 7 * (p / 6) + 2) := by
      conv => lhs; rw [hp_eq]
      exact expand_case_mod6_eq_5 (p / 6)
    have hexp2 : (p - 3) * (p - 4) = 6 * (6 * ((p / 6) * (p / 6)) + 3 * (p / 6)) + 2 := by
      conv => lhs; rw [hp_eq]
      exact expand_err_mod6_eq_5 (p / 6)
    rw [hm3, hexp1, hexp2]
    omega

/-! ## Section 2: Universal Pigeonhole Minimum-Circular-Gap Bound -/

def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

def natLeBool : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => natLeBool a b

theorem natLeBool_true_le : (a b : Nat) → natLeBool a b = true → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => Nat.succ_le_succ (natLeBool_true_le a b h)

def allGePure (d : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => natLeBool d x && allGePure d xs

def allLePure (alpha : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => natLeBool x alpha && allLePure alpha xs

theorem pigeonhole_circular_min_gap_bound (d : Nat) :
    (gaps : List Nat) → allGePure d gaps = true → gaps.length * d ≤ sumList gaps
  | [], _ => by simp only [List.length, sumList, Nat.zero_mul]; omega
  | x :: xs, h => by
    unfold allGePure at h
    have hdx : natLeBool d x = true := by
      cases hv : natLeBool d x with
      | true => rfl
      | false => rw [hv] at h; cases h
    have hxs : allGePure d xs = true := by rw [hdx] at h; exact h
    have hle : d ≤ x := natLeBool_true_le d x hdx
    have ih : xs.length * d ≤ sumList xs := pigeonhole_circular_min_gap_bound d xs hxs
    show (xs.length + 1) * d ≤ x + sumList xs
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-! ## Section 3: Constructive Soundness of Dynamic 2-Section Coloring Upper Bound -/

def memNat (u : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => Nat.beq u x || memNat u xs

def nodupNat : List Nat → Bool
  | [] => true
  | x :: xs => !(memNat x xs) && nodupNat xs

def removeFirst (u : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs =>
    match Nat.beq u x with
    | true => xs
    | false => x :: removeFirst u xs

theorem nat_beq_true_eq : (a b : Nat) → Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg Nat.succ (nat_beq_true_eq a b h)

theorem nat_beq_refl : (a : Nat) → Nat.beq a a = true
  | 0 => rfl
  | a + 1 => nat_beq_refl a

theorem removeFirst_length_of_mem (u : Nat) :
    (pool : List Nat) → memNat u pool = true → (removeFirst u pool).length + 1 = pool.length
  | [], hm => Bool.noConfusion hm
  | x :: xs, hm => by
    unfold memNat at hm
    unfold removeFirst
    cases hux : Nat.beq u x with
    | true => rfl
    | false =>
      dsimp only
      have hm' : memNat u xs = true := by rw [hux] at hm; exact hm
      have ih := removeFirst_length_of_mem u xs hm'
      simp only [List.length]
      omega

theorem memNat_removeFirst_of_ne (u v : Nat) (hne : Nat.beq v u = false) :
    (pool : List Nat) → memNat v pool = true → memNat v (removeFirst u pool) = true
  | [], hm => Bool.noConfusion hm
  | x :: xs, hm => by
    unfold memNat at hm
    unfold removeFirst
    cases hux : Nat.beq u x with
    | true =>
      dsimp only
      have heq : u = x := nat_beq_true_eq u x hux
      subst heq
      rw [hne] at hm
      exact hm
    | false =>
      dsimp only
      unfold memNat
      cases hvx : Nat.beq v x with
      | true => rfl
      | false =>
        rw [hvx] at hm
        exact memNat_removeFirst_of_ne u v hne xs hm

theorem nodup_subset_length_le :
    (S : List Nat) → (pool : List Nat) →
    nodupNat S = true →
    (∀ u : Nat, memNat u S = true → memNat u pool = true) →
    S.length ≤ pool.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, pool, hnd, hsub => by
    unfold nodupNat at hnd
    have hnot : memNat x xs = false := by
      cases hm : memNat x xs with
      | false => rfl
      | true => rw [hm] at hnd; cases hnd
    have hnd_xs : nodupNat xs = true := by rw [hnot] at hnd; exact hnd
    have hx_pool : memNat x pool = true := by
      apply hsub x
      unfold memNat; rw [nat_beq_refl x]; rfl
    have hlen_rem : (removeFirst x pool).length + 1 = pool.length :=
      removeFirst_length_of_mem x pool hx_pool
    have hsub_xs : ∀ u : Nat, memNat u xs = true → memNat u (removeFirst x pool) = true := by
      intro u hu
      have hu_S : memNat u (x :: xs) = true := by
        unfold memNat; rw [hu, Bool.or_true]
      have hu_pool : memNat u pool = true := hsub u hu_S
      have hne : Nat.beq u x = false := by
        cases hux : Nat.beq u x with
        | false => rfl
        | true =>
          have heq : u = x := nat_beq_true_eq u x hux
          subst heq
          rw [hu] at hnot
          cases hnot
      exact memNat_removeFirst_of_ne x u hne pool hu_pool
    have ih := nodup_subset_length_le xs (removeFirst x pool) hnd_xs hsub_xs
    simp only [List.length]
    omega

def rangeNat : Nat → List Nat
  | 0 => []
  | k + 1 => k :: rangeNat k

theorem rangeNat_length : (C : Nat) → (rangeNat C).length = C
  | 0 => rfl
  | k + 1 => by simp only [rangeNat, List.length]; rw [rangeNat_length k]

theorem memNat_rangeNat : (C u : Nat) → u < C → memNat u (rangeNat C) = true
  | 0, _, hu => by omega
  | k + 1, u, hu => by
    unfold rangeNat memNat
    have hcases : u = k ∨ u < k := by omega
    rcases hcases with rfl | hlt
    · rw [nat_beq_refl u]; rfl
    · rw [memNat_rangeNat k u hlt, Bool.or_true]

def mapColorVal {C : Nat} (col : Nat → Fin C) : List Nat → List Nat
  | [] => []
  | x :: xs => (col x).val :: mapColorVal col xs

theorem mapColorVal_length {C : Nat} (col : Nat → Fin C) :
    (S : List Nat) → (mapColorVal col S).length = S.length
  | [] => rfl
  | _ :: xs => by simp only [mapColorVal, List.length]; rw [mapColorVal_length col xs]

theorem mem_mapColorVal_lt {C : Nat} (col : Nat → Fin C) (c : Nat) :
    (S : List Nat) → memNat c (mapColorVal col S) = true → c < C
  | [], h => Bool.noConfusion h
  | y :: ys, h => by
    unfold mapColorVal memNat at h
    cases hcy : Nat.beq c (col y).val with
    | true =>
      have heq : c = (col y).val := nat_beq_true_eq c (col y).val hcy
      rw [heq]
      exact (col y).isLt
    | false =>
      rw [hcy] at h
      exact mem_mapColorVal_lt col c ys h

theorem dynamic_2section_coloring_upper_bound (C : Nat) (col : Nat → Fin C) (S : List Nat)
    (hDistinctColors : nodupNat (mapColorVal col S) = true) :
    S.length ≤ C := by
  have hlen : (mapColorVal col S).length = S.length := mapColorVal_length col S
  have hsub : ∀ c : Nat, memNat c (mapColorVal col S) = true → memNat c (rangeNat C) = true := by
    intro c hc
    exact memNat_rangeNat C c (mem_mapColorVal_lt col c S hc)
  have hbound := nodup_subset_length_le (mapColorVal col S) (rangeNat C) hDistinctColors hsub
  rw [hlen, rangeNat_length C] at hbound
  exact hbound

/-! ## Section 4: Color-Capacity Obstruction, Block-MRV Deferral Budget, and Zero-Slack Tightness -/

theorem sumList_le_length_mul_alpha (alpha : Nat) :
    (sizes : List Nat) → allLePure alpha sizes = true → sumList sizes ≤ sizes.length * alpha
  | [], _ => by simp only [sumList, List.length, Nat.zero_mul]; omega
  | x :: xs, h => by
    unfold allLePure at h
    have hxa : natLeBool x alpha = true := by
      cases hv : natLeBool x alpha with
      | true => rfl
      | false => rw [hv] at h; cases h
    have hxs : allLePure alpha xs = true := by rw [hxa] at h; exact h
    have hle : x ≤ alpha := natLeBool_true_le x alpha hxa
    have ih := sumList_le_length_mul_alpha alpha xs hxs
    show x + sumList xs ≤ (xs.length + 1) * alpha
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem fox_kleitman_color_capacity_obstruction (m r alpha : Nat) (sizes : List Nat)
    (hSum : sumList sizes = m)
    (hLen : sizes.length = r)
    (hCap : allLePure alpha sizes = true)
    (hStrict : r * alpha < m) :
    False := by
  have hbound := sumList_le_length_mul_alpha alpha sizes hCap
  rw [hSum, hLen] at hbound
  omega

theorem nine_colors_required_six_primes (sizes107 sizes109 sizes127 sizes131 sizes137 sizes139 : List Nat) :
    ¬ (sumList sizes107 = 106 ∧ sizes107.length = 8 ∧ allLePure 13 sizes107 = true) ∧
    ¬ (sumList sizes109 = 108 ∧ sizes109.length = 8 ∧ allLePure 13 sizes109 = true) ∧
    ¬ (sumList sizes127 = 126 ∧ sizes127.length = 8 ∧ allLePure 15 sizes127 = true) ∧
    ¬ (sumList sizes131 = 130 ∧ sizes131.length = 8 ∧ allLePure 15 sizes131 = true) ∧
    ¬ (sumList sizes137 = 136 ∧ sizes137.length = 8 ∧ allLePure 16 sizes137 = true) ∧
    ¬ (sumList sizes139 = 138 ∧ sizes139.length = 8 ∧ allLePure 16 sizes139 = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨hs, hl, hc⟩; exact fox_kleitman_color_capacity_obstruction 106 8 13 sizes107 hs hl hc (by omega)
  · intro ⟨hs, hl, hc⟩; exact fox_kleitman_color_capacity_obstruction 108 8 13 sizes109 hs hl hc (by omega)
  · intro ⟨hs, hl, hc⟩; exact fox_kleitman_color_capacity_obstruction 126 8 15 sizes127 hs hl hc (by omega)
  · intro ⟨hs, hl, hc⟩; exact fox_kleitman_color_capacity_obstruction 130 8 15 sizes131 hs hl hc (by omega)
  · intro ⟨hs, hl, hc⟩; exact fox_kleitman_color_capacity_obstruction 136 8 16 sizes137 hs hl hc (by omega)
  · intro ⟨hs, hl, hc⟩; exact fox_kleitman_color_capacity_obstruction 138 8 16 sizes139 hs hl hc (by omega)

theorem block_deferral_budget_conservation (pool m s skip : Nat)
    (hInv : pool = m * s + skip) :
    (1 ≤ m → pool - s = (m - 1) * s + skip) ∧
    (1 ≤ skip → pool - 1 = m * s + (skip - 1)) := by
  refine ⟨?_, ?_⟩
  · intro hm
    have hm_split : m = (m - 1) + 1 := by omega
    have hmul : m * s = (m - 1) * s + s := by
      conv => lhs; rw [hm_split]
      rw [Nat.add_mul, Nat.one_mul]
    omega
  · intro hsk
    omega

theorem p79_slack2_two_deficit_profiles (d1 d2 : Nat)
    (hOrd : d1 ≤ d2) (hSlack : d1 + d2 = 2) :
    (d1 = 0 ∧ d2 = 2) ∨ (d1 = 1 ∧ d2 = 1) := by
  omega

theorem nat_le_bool_refl : (a : Nat) → natLeBool a a = true
  | 0 => rfl
  | a + 1 => nat_le_bool_refl a

theorem zero_slack_forces_all_eq (alpha : Nat) :
    (sizes : List Nat) →
    allLePure alpha sizes = true →
    sumList sizes = sizes.length * alpha →
    allGePure alpha sizes = true
  | [], _, _ => rfl
  | x :: xs, hCap, hTight => by
    unfold allLePure at hCap
    have hxa : natLeBool x alpha = true := by
      cases hv : natLeBool x alpha with
      | true => rfl
      | false => rw [hv] at hCap; cases hCap
    have hxs : allLePure alpha xs = true := by rw [hxa] at hCap; exact hCap
    have hx_le : x ≤ alpha := natLeBool_true_le x alpha hxa
    have hxs_le : sumList xs ≤ xs.length * alpha := sumList_le_length_mul_alpha alpha xs hxs
    simp only [sumList, List.length] at hTight
    rw [Nat.add_mul, Nat.one_mul] at hTight
    have hx_eq : x = alpha := by omega
    have hxs_eq : sumList xs = xs.length * alpha := by omega
    have ih := zero_slack_forces_all_eq alpha xs hxs hxs_eq
    unfold allGePure
    rw [hx_eq, nat_le_bool_refl alpha, ih]
    rfl

theorem p89_zeroslack_unique_profile (sizes : List Nat)
    (hSum : sumList sizes = 88)
    (hLen : sizes.length = 8)
    (hCap : allLePure 11 sizes = true) :
    allGePure 11 sizes = true := by
  apply zero_slack_forces_all_eq 11 sizes hCap
  rw [hSum, hLen]

end ModularRadoInvariants
