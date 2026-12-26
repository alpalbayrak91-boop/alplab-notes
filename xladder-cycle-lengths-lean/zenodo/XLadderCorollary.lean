/-
  XLadderCorollary.lean
  Formalization of X-ladder Corollary 3.1, concrete M = 2 and M = 3 checks,
  connectivity and 2-connectivity of G_M, and formal equivalence between
  XLadder.Cyc and Mathlib's SimpleGraph.Walk.IsCycle.
-/
import XLadderCycleLengths

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

namespace XLadder

/-! ### 1–3. Corollary 3.1 (divisibility by 4, no 1 mod 4, general mod-k obstruction) -/

/-- (1) Every simple cycle in G_M whose length is divisible by 4 has length 4 or 4 * M. -/
theorem cyc_four_dvd {M n : ℕ} {c : ZMod n → V M} (hc : Cyc M n c)
    (h4 : 4 ∣ n) : n = 4 ∨ n = 4 * M := by
  have hS := H2_cycle_lengths hc
  rcases h4 with ⟨q, hq⟩
  rcases hS with h3 | h4' | h4M | ⟨d, _, _, h43⟩
  · omega
  · exact Or.inl h4'
  · exact Or.inr h4M
  · rcases h43 with h2 | h3 <;> omega

/-- (2) G_M has no simple cycle of length congruent to 1 modulo 4. -/
theorem cyc_not_one_mod_four {M n : ℕ} {c : ZMod n → V M} (hc : Cyc M n c) :
    n % 4 ≠ 1 := by
  have hS := H2_cycle_lengths hc
  rcases hS with h3 | h4 | h4M | ⟨d, _, _, h43⟩
  · omega
  · omega
  · omega
  · rcases h43 with h2 | h3 <;> omega

private lemma four_mul_mod_four_mul (M q : ℕ) : (4 * M) % (4 * q) = 4 * (M % q) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · have hlt : 4 * (M % q) < 4 * q := by
      have := Nat.mod_lt M hq
      omega
    have hdecomp : 4 * M = 4 * (M % q) + (4 * q) * (M / q) := by
      have hdiv := (Nat.mod_add_div M q).symm
      calc 4 * M = 4 * (M % q + q * (M / q)) := congrArg (4 * ·) hdiv
        _ = 4 * (M % q) + (4 * q) * (M / q) := by ring
    rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- (3) Corollary 3.1: If 4 ∣ k, 4 ∣ m, M % (k / 4) = 1 % (k / 4), and G_M has a simple
cycle of length n with n % k = m % k, then m % k = 4 % k. -/
theorem cor31 {M n k m : ℕ} {c : ZMod n → V M} (hc : Cyc M n c)
    (hk : 4 ∣ k) (hm : 4 ∣ m) (hM : M % (k / 4) = 1 % (k / 4))
    (hn : n % k = m % k) : m % k = 4 % k := by
  have hn4 : 4 ∣ n := by
    rcases hm with ⟨r, hr⟩
    have h1 : n % 4 = (n % k) % 4 := (Nat.mod_mod_of_dvd n hk).symm
    have h2 : m % 4 = (m % k) % 4 := (Nat.mod_mod_of_dvd m hk).symm
    rw [hn, ← h2] at h1
    omega
  rcases cyc_four_dvd hc hn4 with rfl | rfl
  · exact hn.symm
  · rcases hk with ⟨q, rfl⟩
    have hqdiv : 4 * q / 4 = q := by omega
    rw [hqdiv] at hM
    have hmul : (4 * M) % (4 * q) = 4 % (4 * q) := by
      calc (4 * M) % (4 * q)
          = 4 * (M % q) := four_mul_mod_four_mul M q
        _ = 4 * (1 % q) := by rw [hM]
        _ = (4 * 1) % (4 * q) := (four_mul_mod_four_mul 1 q).symm
        _ = 4 % (4 * q) := by rw [Nat.mul_one]
    rw [← hn, hmul]

/-- Contrapositive cycle-nonexistence form of Corollary 3.1: when 4 ∣ k, 4 ∣ m,
m % k ≠ 4 % k, and M % (k / 4) = 1 % (k / 4), G_M contains no simple cycle of
length ≡ m (mod k). -/
theorem cor31_no_cycle {M n k m : ℕ} (hk : 4 ∣ k) (hm : 4 ∣ m)
    (hm4 : m % k ≠ 4 % k) (hM : M % (k / 4) = 1 % (k / 4)) :
    ¬ ∃ c : ZMod n → V M, Cyc M n c ∧ n % k = m % k := by
  rintro ⟨c, hc, hn⟩
  exact hm4 (cor31 hc hk hm hM hn)

/-- Unbounded family form of Corollary 3.1: for every k ≥ 8 with 4 ∣ k, every m with
4 ∣ m and m % k ≠ 4, and every N, there exists M ≥ max 1 N with M ≡ 1 (mod k / 4)
such that G_M has no simple cycle of length ≡ m (mod k). -/
theorem cor31_arbitrarily_large (k m N : ℕ) (hk8 : 8 ≤ k) (hk : 4 ∣ k)
    (hm : 4 ∣ m) (hm4 : m % k ≠ 4) :
    ∃ M : ℕ, 1 ≤ M ∧ N ≤ M ∧ M % (k / 4) = 1 % (k / 4) ∧
      ∀ {n : ℕ} {c : ZMod n → V M}, Cyc M n c → n % k ≠ m % k := by
  have hMmod : (1 + (k / 4) * N) % (k / 4) = 1 % (k / 4) := by
    rw [Nat.add_mul_mod_self_left]
  refine ⟨1 + (k / 4) * N, by omega, ?_, hMmod, ?_⟩
  · calc N = 1 * N := (Nat.one_mul N).symm
      _ ≤ (k / 4) * N := Nat.mul_le_mul_right N (by omega)
      _ ≤ 1 + (k / 4) * N := Nat.le_add_left _ _
  · intro n c hc hmod
    have h4k : 4 % k = 4 := Nat.mod_eq_of_lt (by omega)
    have heq := cor31 hc hk hm hMmod hmod
    rw [h4k] at heq
    exact hm4 heq

/-! ### 4. Concrete gap/non-vacuity checks for M = 2 and M = 3 -/

/-- Explicit cycle realizations in G_2 for each length in {3, 4, 6, 7, 8}. -/
theorem m2_has_cycle_3 : ∃ c : ZMod 3 → V 2, Cyc 2 3 c :=
  H3_realization 2 3 (by decide) (Or.inl rfl)

theorem m2_has_cycle_4 : ∃ c : ZMod 4 → V 2, Cyc 2 4 c :=
  H3_realization 2 4 (by decide) (Or.inr (Or.inl rfl))

theorem m2_has_cycle_6 : ∃ c : ZMod 6 → V 2, Cyc 2 6 c :=
  H3_realization 2 6 (by decide) (Or.inr (Or.inr (Or.inr ⟨1, by decide, by decide, Or.inl rfl⟩)))

theorem m2_has_cycle_7 : ∃ c : ZMod 7 → V 2, Cyc 2 7 c :=
  H3_realization 2 7 (by decide) (Or.inr (Or.inr (Or.inr ⟨1, by decide, by decide, Or.inr rfl⟩)))

theorem m2_has_cycle_8 : ∃ c : ZMod 8 → V 2, Cyc 2 8 c :=
  H3_realization 2 8 (by decide) (Or.inr (Or.inr (Or.inl rfl)))

/-- Exact simple cycle length spectrum of G_2: {3, 4, 6, 7, 8}. -/
theorem m2_cycle_lengths_iff (n : ℕ) :
    (∃ c : ZMod n → V 2, Cyc 2 n c) ↔ (n = 3 ∨ n = 4 ∨ n = 6 ∨ n = 7 ∨ n = 8) := by
  constructor
  · rintro ⟨c, hc⟩
    rcases H2_cycle_lengths hc with h3 | h4 | h8 | ⟨d, hd1, hd2, h2 | h3'⟩ <;> omega
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact m2_has_cycle_3
    · exact m2_has_cycle_4
    · exact m2_has_cycle_6
    · exact m2_has_cycle_7
    · exact m2_has_cycle_8

/-- Concrete M = 3 non-divisibility by 8 (via H4_no_mod_eight). -/
theorem m3_no_eight_dvd {n : ℕ} {c : ZMod n → V 3} (hc : Cyc 3 n c) : ¬ 8 ∣ n :=
  H4_no_mod_eight hc ⟨1, rfl⟩

/-- Concrete M = 3 non-divisibility by 8 obtained directly by specializing cor31
at k = 8, m = 0, M = 3. -/
theorem m3_no_eight_dvd_via_cor31 {n : ℕ} {c : ZMod n → V 3} (hc : Cyc 3 n c) : ¬ 8 ∣ n := by
  intro h8
  have hn : n % 8 = 0 % 8 := by
    rcases h8 with ⟨q, rfl⟩
    omega
  have h := cor31 (k := 8) (m := 0) hc ⟨2, rfl⟩ ⟨0, rfl⟩ rfl hn
  exact absurd h (by decide)

/-- Exact simple cycle length spectrum of G_3: {3, 4, 6, 7, 10, 11, 12}. -/
theorem m3_cycle_lengths_iff (n : ℕ) :
    (∃ c : ZMod n → V 3, Cyc 3 n c) ↔
      (n = 3 ∨ n = 4 ∨ n = 6 ∨ n = 7 ∨ n = 10 ∨ n = 11 ∨ n = 12) := by
  constructor
  · rintro ⟨c, hc⟩
    rcases H2_cycle_lengths hc with h3 | h4 | h12 | ⟨d, hd1, hd2, h2 | h3'⟩ <;> omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact H3_realization 3 3 (by decide) (Or.inl rfl)
    · exact H3_realization 3 4 (by decide) (Or.inr (Or.inl rfl))
    · exact H3_realization 3 6 (by decide)
        (Or.inr (Or.inr (Or.inr ⟨1, by decide, by decide, Or.inl rfl⟩)))
    · exact H3_realization 3 7 (by decide)
        (Or.inr (Or.inr (Or.inr ⟨1, by decide, by decide, Or.inr rfl⟩)))
    · exact H3_realization 3 10 (by decide)
        (Or.inr (Or.inr (Or.inr ⟨2, by decide, by decide, Or.inl rfl⟩)))
    · exact H3_realization 3 11 (by decide)
        (Or.inr (Or.inr (Or.inr ⟨2, by decide, by decide, Or.inr rfl⟩)))
    · exact H3_realization 3 12 (by decide) (Or.inr (Or.inr (Or.inl rfl)))

/-! ### 5. Connectivity and 2-connectivity of G_M -/

private lemma block_adj_G (M : ℕ) (i : Fin M) (a b : Fin 4)
    (h : (a.val < 2 ∧ 2 ≤ b.val) ∨ (b.val < 2 ∧ 2 ≤ a.val)) :
    (G M).Adj (i, a) (i, b) := by
  rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · exact Or.inl (Or.inl ⟨rfl, ha, hb⟩)
  · exact Or.inr (Or.inl ⟨rfl, hb, ha⟩)

private lemma wire1_adj_G (M : ℕ) (i : ℕ) (hi : i + 1 < M) :
    (G M).Adj (⟨i, by omega⟩, (2 : Fin 4)) (⟨i + 1, hi⟩, (0 : Fin 4)) := by
  exact Or.inl (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))

private lemma wire2_adj_G (M : ℕ) (i : ℕ) (hi : i + 1 < M) :
    (G M).Adj (⟨i, by omega⟩, (3 : Fin 4)) (⟨i + 1, hi⟩, (1 : Fin 4)) := by
  exact Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))

private lemma same_block_reachable_del (M : ℕ) (w : V M) (i : Fin M)
    (a b : Fin 4) (ha : (i, a) ≠ w) (hb : (i, b) ≠ w) :
    ((G M).induce {v : V M | v ≠ w}).Reachable ⟨(i, a), ha⟩ ⟨(i, b), hb⟩ := by
  by_cases hab : a = b
  · subst hab; exact SimpleGraph.Reachable.refl _
  · by_cases ha2 : a.val < 2
    · by_cases hb2 : b.val < 2
      · by_cases hw2 : (i, (2 : Fin 4)) ≠ w
        · have h1 : ((G M).induce {v : V M | v ≠ w}).Adj ⟨(i, a), ha⟩ ⟨(i, (2 : Fin 4)), hw2⟩ :=
            block_adj_G M i a 2 (Or.inl ⟨ha2, by decide⟩)
          have h2 : ((G M).induce {v : V M | v ≠ w}).Adj ⟨(i, (2 : Fin 4)), hw2⟩ ⟨(i, b), hb⟩ :=
            block_adj_G M i 2 b (Or.inr ⟨hb2, by decide⟩)
          exact h1.reachable.trans h2.reachable
        · have hw2eq : (i, (2 : Fin 4)) = w := Classical.byContradiction hw2
          have hw3 : (i, (3 : Fin 4)) ≠ w := by
            intro h; rw [← hw2eq] at h
            have h32 : (3 : Fin 4) = 2 := congrArg Prod.snd h
            exact absurd h32 (by decide)
          have h1 : ((G M).induce {v : V M | v ≠ w}).Adj ⟨(i, a), ha⟩ ⟨(i, (3 : Fin 4)), hw3⟩ :=
            block_adj_G M i a 3 (Or.inl ⟨ha2, by decide⟩)
          have h2 : ((G M).induce {v : V M | v ≠ w}).Adj ⟨(i, (3 : Fin 4)), hw3⟩ ⟨(i, b), hb⟩ :=
            block_adj_G M i 3 b (Or.inr ⟨hb2, by decide⟩)
          exact h1.reachable.trans h2.reachable
      · have h1 : ((G M).induce {v : V M | v ≠ w}).Adj ⟨(i, a), ha⟩ ⟨(i, b), hb⟩ :=
          block_adj_G M i a b (Or.inl ⟨ha2, by omega⟩)
        exact h1.reachable
    · by_cases hb2 : b.val < 2
      · have h1 : ((G M).induce {v : V M | v ≠ w}).Adj ⟨(i, a), ha⟩ ⟨(i, b), hb⟩ :=
          block_adj_G M i a b (Or.inr ⟨hb2, by omega⟩)
        exact h1.reachable
      · by_cases hw0 : (i, (0 : Fin 4)) ≠ w
        · have h1 : ((G M).induce {v : V M | v ≠ w}).Adj ⟨(i, a), ha⟩ ⟨(i, (0 : Fin 4)), hw0⟩ :=
            block_adj_G M i a 0 (Or.inr ⟨by decide, by omega⟩)
          have h2 : ((G M).induce {v : V M | v ≠ w}).Adj ⟨(i, (0 : Fin 4)), hw0⟩ ⟨(i, b), hb⟩ :=
            block_adj_G M i 0 b (Or.inl ⟨by decide, by omega⟩)
          exact h1.reachable.trans h2.reachable
        · have hw0eq : (i, (0 : Fin 4)) = w := Classical.byContradiction hw0
          have hw1 : (i, (1 : Fin 4)) ≠ w := by
            intro h; rw [← hw0eq] at h
            have h10 : (1 : Fin 4) = 0 := congrArg Prod.snd h
            exact absurd h10 (by decide)
          have h1 : ((G M).induce {v : V M | v ≠ w}).Adj ⟨(i, a), ha⟩ ⟨(i, (1 : Fin 4)), hw1⟩ :=
            block_adj_G M i a 1 (Or.inr ⟨by decide, by omega⟩)
          have h2 : ((G M).induce {v : V M | v ≠ w}).Adj ⟨(i, (1 : Fin 4)), hw1⟩ ⟨(i, b), hb⟩ :=
            block_adj_G M i 1 b (Or.inl ⟨by decide, by omega⟩)
          exact h1.reachable.trans h2.reachable

private lemma adj_block_reachable_del (M : ℕ) (w : V M) (i : ℕ) (hi : i + 1 < M)
    (a b : Fin 4)
    (ha : (⟨i, by omega⟩, a) ≠ w) (hb : (⟨i + 1, hi⟩, b) ≠ w) :
    ((G M).induce {v : V M | v ≠ w}).Reachable
      ⟨(⟨i, by omega⟩, a), ha⟩ ⟨(⟨i + 1, hi⟩, b), hb⟩ := by
  by_cases h1 : (⟨i, by omega⟩, (2 : Fin 4)) ≠ w ∧ (⟨i + 1, hi⟩, (0 : Fin 4)) ≠ w
  · have r1 := same_block_reachable_del M w ⟨i, by omega⟩ a 2 ha h1.1
    have rw1 : ((G M).induce {v : V M | v ≠ w}).Adj
        ⟨(⟨i, by omega⟩, (2 : Fin 4)), h1.1⟩ ⟨(⟨i + 1, hi⟩, (0 : Fin 4)), h1.2⟩ :=
      wire1_adj_G M i hi
    have r2 := same_block_reachable_del M w ⟨i + 1, hi⟩ 0 b h1.2 hb
    exact (r1.trans rw1.reachable).trans r2
  · have h2a : (⟨i, by omega⟩, (3 : Fin 4)) ≠ w := by
      intro h
      apply h1
      constructor
      · intro h'; rw [← h] at h'
        have h23 : (2 : Fin 4) = 3 := congrArg Prod.snd h'
        exact absurd h23 (by decide)
      · intro h'; rw [← h] at h'
        have hi_eq : i + 1 = i := congrArg (fun x => x.1.val) h'
        omega
    have h2b : (⟨i + 1, hi⟩, (1 : Fin 4)) ≠ w := by
      intro h
      apply h1
      constructor
      · intro h'; rw [← h] at h'
        have hi_eq : i = i + 1 := congrArg (fun x => x.1.val) h'
        omega
      · intro h'; rw [← h] at h'
        have h01 : (0 : Fin 4) = 1 := congrArg Prod.snd h'
        exact absurd h01 (by decide)
    have r1 := same_block_reachable_del M w ⟨i, by omega⟩ a 3 ha h2a
    have rw2 : ((G M).induce {v : V M | v ≠ w}).Adj
        ⟨(⟨i, by omega⟩, (3 : Fin 4)), h2a⟩ ⟨(⟨i + 1, hi⟩, (1 : Fin 4)), h2b⟩ :=
      wire2_adj_G M i hi
    have r2 := same_block_reachable_del M w ⟨i + 1, hi⟩ 1 b h2b hb
    exact (r1.trans rw2.reachable).trans r2

private lemma le_block_reachable_del (M : ℕ) (w : V M) :
    ∀ (d i : ℕ) (hid : i + d < M) (a b : Fin 4)
      (ha : (⟨i, by omega⟩, a) ≠ w) (hb : (⟨i + d, hid⟩, b) ≠ w),
      ((G M).induce {v : V M | v ≠ w}).Reachable
        ⟨(⟨i, by omega⟩, a), ha⟩ ⟨(⟨i + d, hid⟩, b), hb⟩
  | 0, i, hid, a, b, ha, hb => same_block_reachable_del M w ⟨i, hid⟩ a b ha hb
  | d + 1, i, hid, a, b, ha, hb => by
    have hmid : (⟨i + d, by omega⟩, (0 : Fin 4)) ≠ w ∨ (⟨i + d, by omega⟩, (1 : Fin 4)) ≠ w := by
      by_cases h0 : (⟨i + d, by omega⟩, (0 : Fin 4)) ≠ w
      · exact Or.inl h0
      · have h0eq : (⟨i + d, by omega⟩, (0 : Fin 4)) = w := Classical.byContradiction h0
        right; intro h1; rw [← h0eq] at h1
        have h10 : (1 : Fin 4) = 0 := congrArg Prod.snd h1
        exact absurd h10 (by decide)
    rcases hmid with hm | hm
    · have r1 := le_block_reachable_del M w d i (by omega) a 0 ha hm
      have r2 := adj_block_reachable_del M w (i + d) (by omega) 0 b hm hb
      exact r1.trans r2
    · have r1 := le_block_reachable_del M w d i (by omega) a 1 ha hm
      have r2 := adj_block_reachable_del M w (i + d) (by omega) 1 b hm hb
      exact r1.trans r2

/-- For every M ≥ 1 and every vertex w, G_M - w is connected (2-connectivity of G_M). -/
theorem G_two_connected (M : ℕ) (hM : 1 ≤ M) (w : V M) :
    ((G M).induce {v : V M | v ≠ w}).Connected := by
  have hne : Nonempty {v : V M | v ≠ w} := by
    by_cases h0 : (⟨0, by omega⟩, (0 : Fin 4)) ≠ w
    · exact ⟨⟨(⟨0, by omega⟩, (0 : Fin 4)), h0⟩⟩
    · have h0eq : (⟨0, by omega⟩, (0 : Fin 4)) = w := Classical.byContradiction h0
      refine ⟨⟨(⟨0, by omega⟩, (1 : Fin 4)), ?_⟩⟩
      intro h1; rw [← h0eq] at h1
      have h10 : (1 : Fin 4) = 0 := congrArg Prod.snd h1
      exact absurd h10 (by decide)
  refine ⟨fun u v => ?_⟩
  rcases u with ⟨⟨ui, ua⟩, hu⟩
  rcases v with ⟨⟨vi, va⟩, hv⟩
  by_cases hle : ui.val ≤ vi.val
  · have h := le_block_reachable_del M w (vi.val - ui.val) ui.val (by omega) ua va
      (by simpa using hu) (by
        have heq : (⟨ui.val + (vi.val - ui.val), by omega⟩ : Fin M) = vi := by
          apply Fin.ext; dsimp; omega
        simpa [heq] using hv)
    have heq : (⟨ui.val + (vi.val - ui.val), by omega⟩ : Fin M) = vi := by
      apply Fin.ext; dsimp; omega
    simpa [heq] using h
  · have h := le_block_reachable_del M w (ui.val - vi.val) vi.val (by omega) va ua
      (by simpa using hv) (by
        have heq : (⟨vi.val + (ui.val - vi.val), by omega⟩ : Fin M) = ui := by
          apply Fin.ext; dsimp; omega
        simpa [heq] using hu)
    have heq : (⟨vi.val + (ui.val - vi.val), by omega⟩ : Fin M) = ui := by
      apply Fin.ext; dsimp; omega
    have h' : ((G M).induce {v : V M | v ≠ w}).Reachable ⟨(vi, va), hv⟩ ⟨(ui, ua), hu⟩ := by
      simpa [heq] using h
    exact h'.symm

/-- Explicit M ≥ 2 specialization of 2-connectivity. -/
theorem G_two_connected_of_two_le (M : ℕ) (hM : 2 ≤ M) (w : V M) :
    ((G M).induce {v : V M | v ≠ w}).Connected :=
  G_two_connected M (by omega) w

/-- Every X-ladder G_M with M ≥ 1 is connected. -/
theorem G_connected (M : ℕ) (hM : 1 ≤ M) : (G M).Connected := by
  have hne : Nonempty (V M) := ⟨(⟨0, by omega⟩, (0 : Fin 4))⟩
  refine ⟨fun u v => ?_⟩
  let z0 : V M := (⟨0, by omega⟩, (0 : Fin 4))
  let z1 : V M := (⟨0, by omega⟩, (1 : Fin 4))
  let z2 : V M := (⟨0, by omega⟩, (2 : Fin 4))
  have hz01 : z0 ≠ z1 := by
    intro h; have h' : (0 : Fin 4) = 1 := congrArg Prod.snd h; exact absurd h' (by decide)
  have hz02 : z0 ≠ z2 := by
    intro h; have h' : (0 : Fin 4) = 2 := congrArg Prod.snd h; exact absurd h' (by decide)
  have hz12 : z1 ≠ z2 := by
    intro h; have h' : (1 : Fin 4) = 2 := congrArg Prod.snd h; exact absurd h' (by decide)
  have hex : ∃ w : V M, u ≠ w ∧ v ≠ w := by
    by_cases h0 : u ≠ z0 ∧ v ≠ z0
    · exact ⟨z0, h0⟩
    · by_cases h1 : u ≠ z1 ∧ v ≠ z1
      · exact ⟨z1, h1⟩
      · have hu0 : u = z0 ∨ v = z0 := by
          by_cases hu : u = z0
          · exact Or.inl hu
          · exact Or.inr (Classical.byContradiction (fun hv => h0 ⟨hu, hv⟩))
        have hu1 : u = z1 ∨ v = z1 := by
          by_cases hu : u = z1
          · exact Or.inl hu
          · exact Or.inr (Classical.byContradiction (fun hv => h1 ⟨hu, hv⟩))
        rcases hu0 with rfl | rfl <;> rcases hu1 with h | h
        · exact absurd h hz01
        · rw [h]; exact ⟨z2, hz02, hz12⟩
        · rw [h]; exact ⟨z2, hz12, hz02⟩
        · exact absurd h hz01
  rcases hex with ⟨w, huw, hvw⟩
  have hreach := (G_two_connected M hM w).preconnected ⟨u, huw⟩ ⟨v, hvw⟩
  exact hreach.map ⟨Subtype.val, fun h => h⟩

/-! ### 6. Formal equivalence between XLadder.Cyc and Mathlib SimpleGraph.Walk.IsCycle -/

private def toZMod (k : ℕ) (i : Fin (k + 3)) : ZMod (k + 3) := (i.val : ZMod (k + 3))

private def toFin (k : ℕ) (x : ZMod (k + 3)) : Fin (k + 3) := ⟨x.val, ZMod.val_lt x⟩

private lemma toFin_toZMod (k : ℕ) (i : Fin (k + 3)) : toFin k (toZMod k i) = i := by
  apply Fin.ext
  exact ZMod.val_natCast_of_lt i.isLt

private lemma toZMod_toFin (k : ℕ) (x : ZMod (k + 3)) : toZMod k (toFin k x) = x := by
  apply ZMod.val_injective (k + 3)
  exact ZMod.val_natCast_of_lt (ZMod.val_lt x)

private lemma toZMod_injective (k : ℕ) : Function.Injective (toZMod k) :=
  fun i j h => by rw [← toFin_toZMod k i, ← toFin_toZMod k j, h]

private lemma toFin_injective (k : ℕ) : Function.Injective (toFin k) :=
  fun x y h => by rw [← toZMod_toFin k x, ← toZMod_toFin k y, h]

private lemma toZMod_add_one (k : ℕ) (i : Fin (k + 3)) :
    toZMod k (i + 1) = toZMod k i + 1 := by
  apply ZMod.val_injective (k + 3)
  have h1 : (toZMod k (i + 1)).val = (i + 1).val := ZMod.val_natCast_of_lt (i + 1).isLt
  have h1val : (1 : Fin (k + 3)).val = 1 := by
    rw [Fin.val_one' (k + 3)]
    exact Nat.mod_eq_of_lt (by omega)
  have h2 : (i + 1).val = (i.val + 1) % (k + 3) := by
    rw [Fin.val_add, h1val]
  have h3 : toZMod k i + 1 = ((i.val + 1 : ℕ) : ZMod (k + 3)) := by
    unfold toZMod
    rw [Nat.cast_add, Nat.cast_one]
  rw [h1, h2, h3, ZMod.val_natCast]

private lemma toFin_add_one (k : ℕ) (x : ZMod (k + 3)) :
    toFin k (x + 1) = toFin k x + 1 := by
  apply toZMod_injective k
  rw [toZMod_toFin, toZMod_add_one, toZMod_toFin]

/-- Exact equivalence between the cyclic ZMod-embedding definition `XLadder.Cyc M n`
and Mathlib's `SimpleGraph.Walk.IsCycle` of length `n` on `G M`. -/
theorem cyc_iff_exists_walk_isCycle (M n : ℕ) :
    (∃ c : ZMod n → V M, Cyc M n c) ↔
      ∃ (u : V M) (p : (G M).Walk u u), p.IsCycle ∧ p.length = n := by
  match n with
  | 0 =>
    constructor
    · rintro ⟨_, hc⟩; exact absurd hc.hk (by omega)
    · rintro ⟨_, p, hp, hlen⟩; have := hp.three_le_length; omega
  | 1 =>
    constructor
    · rintro ⟨_, hc⟩; exact absurd hc.hk (by omega)
    · rintro ⟨_, p, hp, hlen⟩; have := hp.three_le_length; omega
  | 2 =>
    constructor
    · rintro ⟨_, hc⟩; exact absurd hc.hk (by omega)
    · rintro ⟨_, p, hp, hlen⟩; have := hp.three_le_length; omega
  | k + 3 =>
    constructor
    · rintro ⟨c, hc⟩
      have hcopy : SimpleGraph.IsContained (SimpleGraph.cycleGraph (k + 3)) (G M) := by
        refine ⟨⟨⟨fun i => c (toZMod k i), fun {i j} hadj => ?_⟩,
          hc.inj.comp (toZMod_injective k)⟩⟩
        rw [SimpleGraph.cycleGraph_adj (n := k + 1)] at hadj
        rcases hadj with hij | hji
        · have hi : i = j + 1 :=
            (sub_eq_iff_eq_add.mp hij).trans (add_comm (1 : Fin (k + 3)) j)
          subst hi
          rw [toZMod_add_one]
          exact (hc.adj (toZMod k j)).symm
        · have hj : j = i + 1 :=
            (sub_eq_iff_eq_add.mp hji).trans (add_comm (1 : Fin (k + 3)) i)
          subst hj
          rw [toZMod_add_one]
          exact hc.adj (toZMod k i)
      exact (SimpleGraph.cycleGraph_isContained_iff (G := G M) (by omega : 2 < k + 3)).mp hcopy
    · rintro ⟨u, p, hp, hlen⟩
      have hcopy : SimpleGraph.IsContained (SimpleGraph.cycleGraph (k + 3)) (G M) :=
        (SimpleGraph.cycleGraph_isContained_iff (G := G M) (by omega : 2 < k + 3)).mpr
          ⟨u, p, hp, hlen⟩
      rcases hcopy with ⟨f⟩
      refine ⟨fun x => f (toFin k x), ⟨by omega, f.injective.comp (toFin_injective k), ?_⟩⟩
      intro x
      have hadj : (SimpleGraph.cycleGraph (k + 3)).Adj (toFin k x) (toFin k x + 1) := by
        rw [SimpleGraph.cycleGraph_adj (n := k + 1)]
        exact Or.inr (add_sub_cancel_left (toFin k x) 1)
      rw [toFin_add_one]
      exact f.toHom.map_adj hadj

/-- Every Mathlib `Walk.IsCycle` in `G M` has length in `S_M`, and for `M ≥ 1` every element
of `S_M` is realized by a Mathlib `Walk.IsCycle`. -/
theorem walk_isCycle_iff_inS (M n : ℕ) (hM : 1 ≤ M) :
    (∃ (u : V M) (p : (G M).Walk u u), p.IsCycle ∧ p.length = n) ↔ InS M n := by
  rw [← cyc_iff_exists_walk_isCycle]
  exact ⟨fun ⟨_, hc⟩ => H2_cycle_lengths hc, H3_realization M n hM⟩

/-- Corollary 3.1 phrased directly for Mathlib's `SimpleGraph.Walk.IsCycle`. -/
theorem walk_isCycle_cor31 {M k m : ℕ} {u : V M} {p : (G M).Walk u u} (hp : p.IsCycle)
    (hk : 4 ∣ k) (hm : 4 ∣ m) (hM : M % (k / 4) = 1 % (k / 4))
    (hn : p.length % k = m % k) : m % k = 4 % k := by
  rcases (cyc_iff_exists_walk_isCycle M p.length).mpr ⟨u, p, hp, rfl⟩ with ⟨c, hc⟩
  exact cor31 hc hk hm hM hn

/-- Odd-M non-divisibility by 8 phrased directly for Mathlib's `SimpleGraph.Walk.IsCycle`. -/
theorem walk_isCycle_no_mod_eight {M : ℕ} {u : V M} {p : (G M).Walk u u}
    (hp : p.IsCycle) (hodd : Odd M) : ¬ 8 ∣ p.length := by
  rcases (cyc_iff_exists_walk_isCycle M p.length).mpr ⟨u, p, hp, rfl⟩ with ⟨c, hc⟩
  exact H4_no_mod_eight hc hodd

end XLadder
