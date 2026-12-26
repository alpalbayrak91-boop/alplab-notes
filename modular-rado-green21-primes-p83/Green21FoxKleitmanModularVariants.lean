import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Fox–Kleitman Modular Rado Bounds (`f(2) = 3`, `c_7 = 6`, `c_37 = 8`), `p`-adic Subset-Product Lifting, and Failure-Arity Localization

This module establishes three results for Ben Green's Open Problem 21 and the Fox–Kleitman prime
modular Rado problem (`FormalConjectures/GreensOpenProblems/21.lean`):

1. **Exact small-prime 3-variable modular chromatic benchmarks**:
   - `c_7(2, 3, -1) = 6` over `(ZMod 7)ˣ` (`green_21_fox_kleitman_modular_c7_lower` and `_upper`).
   - `c_37(7, 20, -1) = 8` over `(ZMod 37)ˣ` (`green_21_fox_kleitman_modular_c37_lower` and `_upper`),
     proved via an index-4 subgroup (`H_9`, 4th powers mod 37) coset pigeonhole decomposition into
     three depth-4 branch-and-bound certificates (355 total nodes, replacing a 1,067-node monolithic
     `decide` tree) and an explicit 8-coloring verified over `36 × 36` pairs.
   - Consequence (`fox_kleitman_modular_three_lower_bound_eight`): any uniform bound `f_3` for the
     open `k = 3` Fox–Kleitman prime-modulus problem satisfies `8 ≤ f_3`.

2. **Exact low-arity prime-modular Rado bounds (`f(1) = 1` and `f(2) = 3`)**:
   - `fox_kleitman_modular_arity_one` (`f(1) ≤ 1`, `decide`-free).
   - `fox_kleitman_modular_arity_two` (`f(2) ≤ 3`, `decide`-free for all primes `p` via the
     fixed-point-free unit permutation `u ↦ -(a_1)⁻¹ a_0 u` and 2-predecessor greedy 3-colouring)
     and `fox_kleitman_modular_two_lower_bound_three` (`3 ≤ f(2)` via the odd cycle `{1, 2, 4}` for
     `x_0 - 2 x_1 ≡ 0 (mod 7)`).

3. **All-arity `p`-adic leading-unit subset-product lifting and failure-arity localization**:
   - `bounded_arity_modular_implies_rado` and `fox_kleitman_modular_implies_green_21`: if prime
     modular Rado boundedness holds with `f(m)` colours for all `1 ≤ m ≤ K`, then integer Rado
     boundedness holds in arity `K` with `∏_{∅ ≠ I ⊆ Fin K} f(|I|)` colours (yielding unconditional
     integer Rado boundedness `arity_rado_bounded_one` and `arity_rado_bounded_two` in arities 1, 2).
   - Explicit bridges to upstream PR `#10543` and `PALOMAR-2026-12-14-000057`
     (`LynnAnalytics/Green21-Palomar`):
     - `not_fox_kleitman_modular_of_not_green_21` and
       `exists_failing_modular_arity_ge_three_of_not_green_21` take `¬ Green21Statement` (matching
       `Green21.green_21` in PR `#10543`) and deduce `¬ FoxKleitmanModularStatement` and a failing
       prime-modular arity `k₀ ≥ 3`.
     - `palomar_unbounded_32_implies_modular_failure_between_3_and_32` takes the exact signature of
       `Green21.unbounded_32` from `LynnAnalytics/Green21-Palomar/Challenge.lean` and localizes the
       prime-modular failure to `3 ≤ k₀ ≤ 32`.
-/

open scoped BigOperators

namespace Green21FoxKleitmanModular

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 37) := ⟨by decide⟩

def a7 : Fin 3 → ℤ := ![2, 3, -1]
def a37 : Fin 3 → ℤ := ![7, 20, -1]

theorem a7_non_rado :
    ∀ I : Finset (Fin 3), I.Nonempty → ¬ (7 : ℤ) ∣ ∑ i ∈ I, a7 i := by
  decide

theorem a37_non_rado :
    ∀ I : Finset (Fin 3), I.Nonempty → ¬ (37 : ℤ) ∣ ∑ i ∈ I, a37 i := by
  decide

/-! ## Part 1: Exact Modular Chromatic Number `c_7(2, 3, -1) = 6` -/

private lemma p7_pair_sol :
    ∀ y : ZMod 7, y ≠ 0 → y ≠ 1 →
      (2 * (1 : ZMod 7) + 3 * y + (-1) * 1 = 0) ∨
      (2 * y + 3 * y + (-1) * 1 = 0) ∨
      (2 * y + 3 * 1 + (-1) * y = 0) ∨
      (2 * 1 + 3 * 1 + (-1) * y = 0) ∨
      (2 * 1 + 3 * y + (-1) * y = 0) := by
  decide

private lemma sum_a7 (x : Fin 3 → (ZMod 7)ˣ) :
    ∑ i : Fin 3, (a7 i : ZMod 7) * (x i : ZMod 7) =
      2 * (x 0 : ZMod 7) + 3 * (x 1 : ZMod 7) + (-1 : ZMod 7) * (x 2 : ZMod 7) := by
  simp [Fin.sum_univ_three, a7]

private lemma p7_no_same_color (col : (ZMod 7)ˣ → Fin 5)
    (hcol : ∀ x : Fin 3 → (ZMod 7)ˣ, (∃ m, ∀ i, col (x i) = m) →
      ∑ i, (a7 i : ZMod 7) * (x i : ZMod 7) ≠ 0) :
    Function.Injective col := by
  intro u v huv
  by_contra hne
  let y : (ZMod 7)ˣ := u⁻¹ * v
  have hy0 : (y : ZMod 7) ≠ 0 := Units.ne_zero y
  have hy1 : (y : ZMod 7) ≠ 1 := by
    intro h
    apply hne
    have h1 : y = 1 := Units.ext h
    have : u * y = u * 1 := congrArg (u * ·) h1
    simpa [y] using this.symm
  have hdisj := p7_pair_sol (y : ZMod 7) hy0 hy1
  have huy : (u : ZMod 7) * (y : ZMod 7) = (v : ZMod 7) := by
    have : u * y = v := by simp [y]
    exact congrArg Units.val this
  rcases hdisj with h | h | h | h | h
  · apply hcol ![u, v, u] ⟨col u, fun i => by fin_cases i <;> simp [huv]⟩
    rw [sum_a7]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    have hmul := congrArg ((u : ZMod 7) * ·) h
    simp only [mul_zero] at hmul
    rw [← hmul, ← huy]; ring
  · apply hcol ![v, v, u] ⟨col u, fun i => by fin_cases i <;> simp [huv]⟩
    rw [sum_a7]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    have hmul := congrArg ((u : ZMod 7) * ·) h
    simp only [mul_zero] at hmul
    rw [← hmul, ← huy]; ring
  · apply hcol ![v, u, v] ⟨col u, fun i => by fin_cases i <;> simp [huv]⟩
    rw [sum_a7]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    have hmul := congrArg ((u : ZMod 7) * ·) h
    simp only [mul_zero] at hmul
    rw [← hmul, ← huy]; ring
  · apply hcol ![u, u, v] ⟨col u, fun i => by fin_cases i <;> simp [huv]⟩
    rw [sum_a7]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    have hmul := congrArg ((u : ZMod 7) * ·) h
    simp only [mul_zero] at hmul
    rw [← hmul, ← huy]; ring
  · apply hcol ![u, v, v] ⟨col u, fun i => by fin_cases i <;> simp [huv]⟩
    rw [sum_a7]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    have hmul := congrArg ((u : ZMod 7) * ·) h
    simp only [mul_zero] at hmul
    rw [← hmul, ← huy]; ring

private lemma nat_ne_zero_zmod7 (i : Fin 6) : ((i.val + 1 : ℕ) : ZMod 7) ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_zero] at hv
  omega

private def u7 (i : Fin 6) : (ZMod 7)ˣ :=
  Units.mk0 ((i.val + 1 : ℕ) : ZMod 7) (nat_ne_zero_zmod7 i)

private lemma u7_inj : Function.Injective u7 := by
  intro i j hij
  have hval : ((i.val + 1 : ℕ) : ZMod 7) = ((j.val + 1 : ℕ) : ZMod 7) := by
    simpa [u7] using congrArg Units.val hij
  have hv := congrArg ZMod.val hval
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  exact Fin.ext (by omega)

theorem green_21_fox_kleitman_modular_c7_lower :
    ¬ ∃ col : (ZMod 7)ˣ → Fin 5,
      ∀ x : Fin 3 → (ZMod 7)ˣ, (∃ m, ∀ i, col (x i) = m) →
        ∑ i, (a7 i : ZMod 7) * (x i : ZMod 7) ≠ 0 := by
  rintro ⟨col, hcol⟩
  have hinj : Function.Injective (col ∘ u7) :=
    (p7_no_same_color col hcol).comp u7_inj
  have hcard := Fintype.card_le_of_injective (col ∘ u7) hinj
  simp at hcard

theorem green_21_fox_kleitman_modular_c7_upper :
    ∃ col : (ZMod 7)ˣ → Fin 6,
      ∀ x : Fin 3 → (ZMod 7)ˣ, (∃ m, ∀ i, col (x i) = m) →
        ∑ i, (a7 i : ZMod 7) * (x i : ZMod 7) ≠ 0 := by
  refine ⟨fun u => ⟨(u : ZMod 7).val - 1, by
    have hlt : (u : ZMod 7).val < 7 := ZMod.val_lt (u : ZMod 7)
    have hne : (u : ZMod 7).val ≠ 0 := fun h0 =>
      Units.ne_zero u ((ZMod.val_eq_zero _).mp h0)
    omega⟩, ?_⟩
  intro x ⟨m, hm⟩ hsum
  have h01 : (x 0 : ZMod 7).val = (x 1 : ZMod 7).val := by
    have h0 := congrArg Fin.val (hm 0)
    have h1 := congrArg Fin.val (hm 1)
    have hz0 : (x 0 : ZMod 7).val ≠ 0 := fun h => Units.ne_zero (x 0) ((ZMod.val_eq_zero _).mp h)
    have hz1 : (x 1 : ZMod 7).val ≠ 0 := fun h => Units.ne_zero (x 1) ((ZMod.val_eq_zero _).mp h)
    simp only at h0 h1
    omega
  have h02 : (x 0 : ZMod 7).val = (x 2 : ZMod 7).val := by
    have h0 := congrArg Fin.val (hm 0)
    have h2 := congrArg Fin.val (hm 2)
    have hz0 : (x 0 : ZMod 7).val ≠ 0 := fun h => Units.ne_zero (x 0) ((ZMod.val_eq_zero _).mp h)
    have hz2 : (x 2 : ZMod 7).val ≠ 0 := fun h => Units.ne_zero (x 2) ((ZMod.val_eq_zero _).mp h)
    simp only at h0 h2
    omega
  have hx1 : (x 1 : ZMod 7) = (x 0 : ZMod 7) := ZMod.val_injective 7 h01.symm
  have hx2 : (x 2 : ZMod 7) = (x 0 : ZMod 7) := ZMod.val_injective 7 h02.symm
  rw [sum_a7, hx1, hx2] at hsum
  have h4 : (4 : ZMod 7) * (x 0 : ZMod 7) = 0 := by
    have : (2 : ZMod 7) * (x 0 : ZMod 7) + 3 * (x 0 : ZMod 7) + (-1 : ZMod 7) * (x 0 : ZMod 7) =
        (4 : ZMod 7) * (x 0 : ZMod 7) := by ring
    rwa [← this]
  have h4ne : (4 : ZMod 7) ≠ 0 := by decide
  exact Units.ne_zero (x 0) ((mul_eq_zero.mp h4).resolve_left h4ne)

/-! ## Part 2: Exact Modular Chromatic Number `c_37(7, 20, -1) = 8` -/

private def allRange : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && allRange n f

private lemma allRange_true : ∀ (n : Nat) (f : Nat → Bool),
    allRange n f = true → ∀ k < n, f k = true
  | 0, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, f, h, k, hk => by
    simp only [allRange, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact allRange_true n f h.2 k hlt
    · exact h.1

private lemma sum_a37 (x : Fin 3 → (ZMod 37)ˣ) :
    ∑ i : Fin 3, (a37 i : ZMod 37) * (x i : ZMod 37) =
      7 * (x 0 : ZMod 37) + 20 * (x 1 : ZMod 37) + (-1 : ZMod 37) * (x 2 : ZMod 37) := by
  simp [Fin.sum_univ_three, a37]

private def isSol37 (x y z : Nat) : Bool :=
  (7 * x + 20 * y) % 37 == z

private def conflictPair37 (v w : Nat) : Bool :=
  isSol37 v v w || isSol37 v w v || isSol37 w v v ||
  isSol37 w w v || isSol37 w v w || isSol37 v w w

private def conflictAdded37 (chosen : List Nat) (v w : Nat) : Bool :=
  conflictPair37 v w ||
  chosen.any (fun u =>
    isSol37 v u w || isSol37 v w u || isSol37 u v w ||
    isSol37 u w v || isSol37 w v u || isSol37 w u v)

private lemma conflictAdded37_false (T : Finset Nat)
    (hT : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, isSol37 x y z = false)
    (chosen : List Nat) (hch : ∀ x ∈ chosen, x ∈ T)
    (v w : Nat) (hv : v ∈ T) (hw : w ∈ T) :
    conflictAdded37 chosen v w = false := by
  unfold conflictAdded37 conflictPair37
  rw [hT v hv v hv w hw, hT v hv w hw v hv, hT w hw v hv v hv,
      hT w hw w hw v hv, hT w hw v hv w hw, hT v hv w hw w hw]
  simp only [Bool.false_or]
  rw [List.any_eq_false]
  intro u hu
  have huT : u ∈ T := hch u hu
  rw [hT v hv u huT w hw, hT v hv w hw u huT, hT u huT v hv w hw,
      hT u huT w hw v hv, hT w hw v hv u huT, hT w hw u huT v hv]
  simp

private def dfs37 : Nat → List Nat → List Nat → Nat → Bool
  | _, _, _, 0 => true
  | 0, _, _, _ + 1 => false
  | _, _, [], _ + 1 => false
  | fuel + 1, chosen, v :: rest, need + 1 =>
    if rest.length < need then false
    else
      let nextCands := rest.filter (fun w => !conflictAdded37 chosen v w)
      if dfs37 fuel (v :: chosen) nextCands need then true
      else dfs37 fuel chosen rest (need + 1)

private lemma dfs37_sound (T : Finset Nat)
    (hT : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, isSol37 x y z = false) :
    ∀ (fuel : Nat) (chosen cands : List Nat) (need : Nat),
      cands.length ≤ fuel →
      (∀ x ∈ chosen, x ∈ T) →
      need ≤ (cands.filter (fun x => decide (x ∈ T))).length →
      dfs37 fuel chosen cands need = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro chosen cands need hlen hch hneed
    have hc : cands = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hc
    cases need with
    | zero => simp [dfs37]
    | succ k => simp at hneed
  | succ fuel ih =>
    intro chosen cands need hlen hch hneed
    cases need with
    | zero => simp [dfs37]
    | succ k =>
      cases cands with
      | nil => simp at hneed
      | cons v rest =>
        simp only [List.length_cons] at hlen
        have hrest_le : rest.length ≤ fuel := Nat.le_of_succ_le_succ hlen
        have hlen_filter : (rest.filter (fun x => decide (x ∈ T))).length ≤ rest.length :=
          List.length_filter_le _ _
        have hnotlt : ¬ rest.length < k := by
          have h1 : ((v :: rest).filter (fun x => decide (x ∈ T))).length ≤ 1 + rest.length := by
            by_cases hv : v ∈ T <;> simp [hv] <;> omega
          omega
        simp only [dfs37, hnotlt, ↓reduceIte]
        by_cases hv : v ∈ T
        · have hch' : ∀ x ∈ v :: chosen, x ∈ T := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact hv
            · exact hch x hx'
          let nextCands := rest.filter (fun w => !conflictAdded37 chosen v w)
          have hnext_eq : nextCands.filter (fun x => decide (x ∈ T)) =
              rest.filter (fun x => decide (x ∈ T)) := by
            simp only [nextCands, List.filter_filter]
            apply List.filter_congr
            intro w _
            by_cases hw : w ∈ T
            · simp [hw, conflictAdded37_false T hT chosen hch v w hv hw]
            · simp [hw]
          have hneed' : k ≤ (nextCands.filter (fun x => decide (x ∈ T))).length := by
            rw [hnext_eq]
            simp [hv] at hneed
            omega
          have hnext_le : nextCands.length ≤ fuel :=
            le_trans (List.length_filter_le _ _) hrest_le
          have h1 := ih (v :: chosen) nextCands k hnext_le hch' hneed'
          simp [nextCands, h1]
        · have hneed' : k + 1 ≤ (rest.filter (fun x => decide (x ∈ T))).length := by
            simp [hv] at hneed
            exact hneed
          have h2 := ih chosen rest (k + 1) hrest_le hch hneed'
          split_ifs
          · rfl
          · exact h2

private def candsAfter37 (r : Nat) : List Nat :=
  ((List.range' 2 35).filter (fun w => decide (w ≠ r))).filter
    (fun w => !conflictAdded37 [] 1 w && !conflictAdded37 [1] r w)

private theorem dfs37_r7_false : dfs37 19 [7, 1] (candsAfter37 7) 4 = false := by decide
private theorem dfs37_r10_false : dfs37 18 [10, 1] (candsAfter37 10) 4 = false := by decide
private theorem dfs37_r12_false : dfs37 17 [12, 1] (candsAfter37 12) 4 = false := by decide

private lemma candsAfter37_7_len : (candsAfter37 7).length ≤ 19 := by decide
private lemma candsAfter37_10_len : (candsAfter37 10).length ≤ 18 := by decide
private lemma candsAfter37_12_len : (candsAfter37 12).length ≤ 17 := by decide

private def coset37 (x : Nat) : Fin 4 :=
  let x2 := (x * x) % 37
  let x4 := (x2 * x2) % 37
  let x8 := (x4 * x4) % 37
  let r := (x8 * x) % 37
  if r == 1 then 0
  else if r == 6 then 1
  else if r == 31 then 2
  else 3

private def coset37Rel (x y : Nat) : Bool :=
  (y == (x * 9) % 37) || (x == (y * 9) % 37) ||
  (y == (x * 7) % 37) || (x == (y * 7) % 37) ||
  (y == (x * 10) % 37) || (x == (y * 10) % 37) ||
  (y == (x * 12) % 37) || (x == (y * 12) % 37)

private def coset37PairOk (i j : Nat) : Bool :=
  (i == j) || (coset37 (i + 1) != coset37 (j + 1)) || coset37Rel (i + 1) (j + 1)

private theorem coset37_allRange :
    allRange 36 (fun i => allRange 36 (fun j => coset37PairOk i j)) = true := by
  decide

private lemma nat_ne_zero_zmod37 (i : Fin 36) : ((i.val + 1 : ℕ) : ZMod 37) ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_zero] at hv
  omega

private def u37 (i : Fin 36) : (ZMod 37)ˣ :=
  Units.mk0 ((i.val + 1 : ℕ) : ZMod 37) (nat_ne_zero_zmod37 i)

private lemma u37_val_inj : Function.Injective (fun i : Fin 36 => (u37 i : ZMod 37)) := by
  intro i j hij
  have hval : ((i.val + 1 : ℕ) : ZMod 37) = ((j.val + 1 : ℕ) : ZMod 37) := by
    simpa [u37] using hij
  have hv := congrArg ZMod.val hval
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  exact Fin.ext (by omega)

private lemma zmod37_sol_of_isSol37 (x y z : ZMod 37)
    (h : isSol37 x.val y.val z.val = true) :
    (7 : ZMod 37) * x + (20 : ZMod 37) * y + (-1 : ZMod 37) * z = 0 := by
  unfold isSol37 at h
  have hmod : (7 * x.val + 20 * y.val) % 37 = z.val := by simpa using h
  have hcast : ((7 * x.val + 20 * y.val : ℕ) : ZMod 37) = (z.val : ZMod 37) := by
    rw [← ZMod.natCast_mod (7 * x.val + 20 * y.val) 37, hmod]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val] at hcast
  rw [← hcast]
  ring

private lemma dfs37_branch_contradiction
    (T : Finset Nat) (hTcard : 6 ≤ T.card)
    (hT_range : ∀ n ∈ T, 1 ≤ n ∧ n ≤ 36)
    (hT_sf : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, isSol37 x y z = false)
    (h1T : 1 ∈ T) (r : Nat) (hrT : r ∈ T) (hr1 : r ≠ 1)
    (fuel : Nat) (hfuel : (candsAfter37 r).length ≤ fuel)
    (hdfsf : dfs37 fuel [r, 1] (candsAfter37 r) 4 = false) : False := by
  have hcands_eq : (candsAfter37 r).filter (fun x => decide (x ∈ T)) =
      ((List.range' 2 35).filter (fun w => decide (w ≠ r))).filter (fun x => decide (x ∈ T)) := by
    simp only [candsAfter37, List.filter_filter]
    apply List.filter_congr
    intro w _
    by_cases hw : w ∈ T
    · have h1w := conflictAdded37_false T hT_sf [] (fun _ h => by cases h) 1 w h1T hw
      have hrw := conflictAdded37_false T hT_sf [1]
        (fun x hx => by simp at hx; subst hx; exact h1T) r w hrT hw
      simp [hw, h1w, hrw]
    · simp [hw]
  have hTsub : (T.erase 1).erase r ⊆
      (((List.range' 2 35).filter (fun w => decide (w ≠ r))).filter
        (fun x => decide (x ∈ T))).toFinset := by
    intro n hn
    have hnr : n ≠ r := (Finset.mem_erase.mp hn).1
    have hn1 : n ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hn).2).1
    have hnT : n ∈ T := (Finset.mem_erase.mp (Finset.mem_erase.mp hn).2).2
    have hbounds := hT_range n hnT
    rw [List.mem_toFinset, List.mem_filter, List.mem_filter, List.mem_range']
    exact ⟨⟨⟨n - 2, by omega, by omega⟩, decide_eq_true hnr⟩, decide_eq_true hnT⟩
  have hr_erase : r ∈ T.erase 1 := Finset.mem_erase.mpr ⟨hr1, hrT⟩
  have hcard4 : 4 ≤ ((T.erase 1).erase r).card := by
    rw [Finset.card_erase_of_mem hr_erase, Finset.card_erase_of_mem h1T]
    omega
  have hneed4 : 4 ≤ ((candsAfter37 r).filter (fun x => decide (x ∈ T))).length := by
    rw [hcands_eq]
    calc 4 ≤ ((T.erase 1).erase r).card := hcard4
      _ ≤ ((((List.range' 2 35).filter (fun w => decide (w ≠ r))).filter
            (fun x => decide (x ∈ T))).toFinset).card := Finset.card_le_card hTsub
      _ ≤ (((List.range' 2 35).filter (fun w => decide (w ≠ r))).filter
            (fun x => decide (x ∈ T))).length := List.toFinset_card_le _
  have hch : ∀ x ∈ ([r, 1] : List Nat), x ∈ T := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hrT
    · exact h1T
  have htrue : dfs37 fuel [r, 1] (candsAfter37 r) 4 = true :=
    dfs37_sound T hT_sf fuel [r, 1] (candsAfter37 r) 4 hfuel hch hneed4
  rw [hdfsf] at htrue
  cases htrue

private lemma scaled_set_contradiction
    (col : (ZMod 37)ˣ → Fin 7)
    (hcol : ∀ x : Fin 3 → (ZMod 37)ˣ, (∃ m, ∀ i, col (x i) = m) →
      ∑ i, (a37 i : ZMod 37) * (x i : ZMod 37) ≠ 0)
    (m : Fin 7)
    (S : Finset (Fin 36)) (hS : ∀ i ∈ S, col (u37 i) = m) (hScard : 6 ≤ S.card)
    (ib it : Fin 36) (hib : ib ∈ S) (hit : it ∈ S)
    (r : Nat) (hr_lt : 1 ≤ r ∧ r < 37)
    (hrel : it.val + 1 = ((ib.val + 1) * r) % 37)
    (hcases : r = 9 ∨ r = 7 ∨ r = 10 ∨ r = 12) : False := by
  let Sval : Finset (ZMod 37) := S.image (fun i => (u37 i : ZMod 37))
  have hSval_card : 6 ≤ Sval.card := by
    rwa [Finset.card_image_of_injective S u37_val_inj]
  let u0 : ZMod 37 := (u37 ib : ZMod 37)
  have hu0 : u0 ∈ Sval := Finset.mem_image.mpr ⟨ib, hib, rfl⟩
  have hu0_ne0 : u0 ≠ 0 := Units.ne_zero (u37 ib)
  let Tval : Finset (ZMod 37) := Sval.image (fun x => u0⁻¹ * x)
  have hmul_inj : Function.Injective (fun x : ZMod 37 => u0⁻¹ * x) :=
    mul_right_injective₀ (inv_ne_zero hu0_ne0)
  have hTval_card : 6 ≤ Tval.card := by
    rwa [Finset.card_image_of_injective Sval hmul_inj]
  have h1Tval : (1 : ZMod 37) ∈ Tval :=
    Finset.mem_image.mpr ⟨u0, hu0, inv_mul_cancel₀ hu0_ne0⟩
  have hrTval : ((r : ℕ) : ZMod 37) ∈ Tval := by
    refine Finset.mem_image.mpr ⟨(u37 it : ZMod 37), Finset.mem_image.mpr ⟨it, hit, rfl⟩, ?_⟩
    have hv : (u37 it : ZMod 37) = u0 * ((r : ℕ) : ZMod 37) := by
      change ((it.val + 1 : ℕ) : ZMod 37) = ((ib.val + 1 : ℕ) : ZMod 37) * ((r : ℕ) : ZMod 37)
      rw [hrel, ZMod.natCast_mod, Nat.cast_mul]
    rw [hv, ← mul_assoc, inv_mul_cancel₀ hu0_ne0, one_mul]
  have hTval_ne0 : ∀ x ∈ Tval, x ≠ 0 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
    rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
    exact mul_ne_zero (inv_ne_zero hu0_ne0) (Units.ne_zero (u37 i))
  have hTval_sf : ∀ x ∈ Tval, ∀ y ∈ Tval, ∀ z ∈ Tval,
      (7 : ZMod 37) * x + (20 : ZMod 37) * y + (-1 : ZMod 37) * z ≠ 0 := by
    intro x hx y hy z hz hzero
    rcases Finset.mem_image.mp hx with ⟨sx, hsx, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨sy, hsy, rfl⟩
    rcases Finset.mem_image.mp hz with ⟨sz, hsz, rfl⟩
    rcases Finset.mem_image.mp hsx with ⟨ix, hix, rfl⟩
    rcases Finset.mem_image.mp hsy with ⟨iy, hiy, rfl⟩
    rcases Finset.mem_image.mp hsz with ⟨iz, hiz, rfl⟩
    have hixm : col (u37 ix) = m := hS ix hix
    have hiym : col (u37 iy) = m := hS iy hiy
    have hizm : col (u37 iz) = m := hS iz hiz
    apply hcol ![u37 ix, u37 iy, u37 iz] ⟨m, fun i => by fin_cases i <;> assumption⟩
    rw [sum_a37]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    have hmul := congrArg (u0 * ·) hzero
    simp only [mul_zero] at hmul
    have hu0inv : u0 * u0⁻¹ = 1 := mul_inv_cancel₀ hu0_ne0
    calc (7 : ZMod 37) * (u37 ix : ZMod 37) + 20 * (u37 iy : ZMod 37) +
          (-1 : ZMod 37) * (u37 iz : ZMod 37)
        = (u0 * u0⁻¹) * (7 * (u37 ix : ZMod 37) + 20 * (u37 iy : ZMod 37) +
            (-1) * (u37 iz : ZMod 37)) := by rw [hu0inv, one_mul]
      _ = u0 * (7 * (u0⁻¹ * (u37 ix : ZMod 37)) + 20 * (u0⁻¹ * (u37 iy : ZMod 37)) +
            (-1) * (u0⁻¹ * (u37 iz : ZMod 37))) := by ring
      _ = 0 := hmul
  let T : Finset Nat := Tval.image ZMod.val
  have hTcard : 6 ≤ T.card := by
    rwa [Finset.card_image_of_injective Tval (ZMod.val_injective 37)]
  have h1T : 1 ∈ T := Finset.mem_image.mpr ⟨1, h1Tval, ZMod.val_one 37⟩
  have hrT : r ∈ T := by
    refine Finset.mem_image.mpr ⟨((r : ℕ) : ZMod 37), hrTval, ?_⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hr_lt.2]
  have hT_range : ∀ n ∈ T, 1 ≤ n ∧ n ≤ 36 := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨x, hx, rfl⟩
    have hlt : x.val < 37 := ZMod.val_lt x
    have hne : x.val ≠ 0 := fun h => hTval_ne0 x hx ((ZMod.val_eq_zero x).mp h)
    omega
  have hT_sf : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, isSol37 x y z = false := by
    intro x hx y hy z hz
    rcases Finset.mem_image.mp hx with ⟨zx, hzx, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨zy, hzy, rfl⟩
    rcases Finset.mem_image.mp hz with ⟨zz, hzz, rfl⟩
    cases hb : isSol37 zx.val zy.val zz.val
    · rfl
    · exact absurd (zmod37_sol_of_isSol37 zx zy zz hb) (hTval_sf zx hzx zy hzy zz hzz)
  rcases hcases with rfl | rfl | rfl | rfl
  · have h9 : isSol37 9 1 9 = false := hT_sf 9 hrT 1 h1T 9 hrT
    revert h9; decide
  · exact dfs37_branch_contradiction T hTcard hT_range hT_sf h1T 7 hrT (by decide)
      19 candsAfter37_7_len dfs37_r7_false
  · exact dfs37_branch_contradiction T hTcard hT_range hT_sf h1T 10 hrT (by decide)
      18 candsAfter37_10_len dfs37_r10_false
  · exact dfs37_branch_contradiction T hTcard hT_range hT_sf h1T 12 hrT (by decide)
      17 candsAfter37_12_len dfs37_r12_false

theorem green_21_fox_kleitman_modular_c37_lower :
    ¬ ∃ col : (ZMod 37)ˣ → Fin 7,
      ∀ x : Fin 3 → (ZMod 37)ˣ, (∃ m, ∀ i, col (x i) = m) →
        ∑ i, (a37 i : ZMod 37) * (x i : ZMod 37) ≠ 0 := by
  rintro ⟨col, hcol⟩
  have hpig : Fintype.card (Fin 7) * 5 < Fintype.card (Fin 36) := by decide
  obtain ⟨m, hm⟩ :=
    Fintype.exists_lt_card_fiber_of_mul_lt_card (f := fun i : Fin 36 => col (u37 i)) hpig
  let S : Finset (Fin 36) := Finset.univ.filter (fun i : Fin 36 => col (u37 i) = m)
  have hScard : 6 ≤ S.card := hm
  have hS : ∀ i ∈ S, col (u37 i) = m := fun i hi => (Finset.mem_filter.mp hi).2
  have hcos_lt : Fintype.card (Fin 4) * 1 < Fintype.card S := by
    rw [Fintype.card_fin, Fintype.card_coe]
    omega
  obtain ⟨c0, hc0⟩ :=
    Fintype.exists_lt_card_fiber_of_mul_lt_card
      (f := fun x : S => coset37 (x.1.val + 1)) hcos_lt
  let F : Finset S := Finset.univ.filter (fun x : S => coset37 (x.1.val + 1) = c0)
  have hFcard : 2 ≤ F.card := hc0
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
  obtain ⟨b, hb_er⟩ := Finset.card_pos.mp (show 0 < (F.erase a).card by
    rw [Finset.card_erase_of_mem ha]; omega)
  have hab : a ≠ b := (Finset.mem_erase.mp hb_er).1.symm
  have hb : b ∈ F := (Finset.mem_erase.mp hb_er).2
  have hcos : coset37 (a.1.val + 1) = coset37 (b.1.val + 1) :=
    ((Finset.mem_filter.mp ha).2).trans ((Finset.mem_filter.mp hb).2).symm
  have hab_val : a.1.val ≠ b.1.val := fun h => hab (Subtype.ext (Fin.ext h))
  have hrow := allRange_true 36 _ coset37_allRange a.1.val a.1.isLt
  have hpair := allRange_true 36 _ hrow b.1.val b.1.isLt
  unfold coset37PairOk at hpair
  have hij_f : (a.1.val == b.1.val) = false := beq_eq_false_iff_ne.mpr hab_val
  have hcos_f : (coset37 (a.1.val + 1) != coset37 (b.1.val + 1)) = false := by
    simp [hcos]
  rw [hij_f, hcos_f] at hpair
  simp only [Bool.false_or] at hpair
  unfold coset37Rel at hpair
  simp only [Bool.or_eq_true, beq_iff_eq] at hpair
  rcases hpair with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact scaled_set_contradiction col hcol m S hS hScard a.1 b.1 a.2 b.2 9
      (by omega) h (Or.inl rfl)
  · exact scaled_set_contradiction col hcol m S hS hScard b.1 a.1 b.2 a.2 9
      (by omega) h (Or.inl rfl)
  · exact scaled_set_contradiction col hcol m S hS hScard a.1 b.1 a.2 b.2 7
      (by omega) h (Or.inr (Or.inl rfl))
  · exact scaled_set_contradiction col hcol m S hS hScard b.1 a.1 b.2 a.2 7
      (by omega) h (Or.inr (Or.inl rfl))
  · exact scaled_set_contradiction col hcol m S hS hScard a.1 b.1 a.2 b.2 10
      (by omega) h (Or.inr (Or.inr (Or.inl rfl)))
  · exact scaled_set_contradiction col hcol m S hS hScard b.1 a.1 b.2 a.2 10
      (by omega) h (Or.inr (Or.inr (Or.inl rfl)))
  · exact scaled_set_contradiction col hcol m S hS hScard a.1 b.1 a.2 b.2 12
      (by omega) h (Or.inr (Or.inr (Or.inr rfl)))
  · exact scaled_set_contradiction col hcol m S hS hScard b.1 a.1 b.2 a.2 12
      (by omega) h (Or.inr (Or.inr (Or.inr rfl)))

private def col37Val : Nat → Fin 8
  | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 1 | 5 => 2 | 6 => 0
  | 7 => 2 | 8 => 1 | 9 => 1 | 10 => 2 | 11 => 3 | 12 => 2
  | 13 => 1 | 14 => 3 | 15 => 1 | 16 => 4 | 17 => 3 | 18 => 4
  | 19 => 0 | 20 => 5 | 21 => 4 | 22 => 4 | 23 => 5 | 24 => 5
  | 25 => 6 | 26 => 5 | 27 => 6 | 28 => 3 | 29 => 4 | 30 => 6
  | 31 => 7 | 32 => 6 | 33 => 2 | 34 => 7 | 35 => 7 | 36 => 7
  | _ => 0

private def col37PairOk (i j : Nat) : Bool :=
  let xv := i + 1
  let yv := j + 1
  let zv := (7 * xv + 20 * yv) % 37
  (zv == 0) || (col37Val xv != col37Val yv) || (col37Val xv != col37Val zv)

private theorem col37Val_allRange :
    allRange 36 (fun i => allRange 36 (fun j => col37PairOk i j)) = true := by
  decide

private theorem col37Val_valid (x y : Fin 36) :
    let xv := x.val + 1
    let yv := y.val + 1
    let zv := (7 * xv + 20 * yv) % 37
    zv = 0 ∨ col37Val xv ≠ col37Val yv ∨ col37Val xv ≠ col37Val zv := by
  have hrow := allRange_true 36 _ col37Val_allRange x.val x.isLt
  have hpair := allRange_true 36 _ hrow y.val y.isLt
  unfold col37PairOk at hpair
  simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hpair
  rcases hpair with (h0 | h1) | h2
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h2)

theorem green_21_fox_kleitman_modular_c37_upper :
    ∃ col : (ZMod 37)ˣ → Fin 8,
      ∀ x : Fin 3 → (ZMod 37)ˣ, (∃ m, ∀ i, col (x i) = m) →
        ∑ i, (a37 i : ZMod 37) * (x i : ZMod 37) ≠ 0 := by
  refine ⟨fun u => col37Val (u : ZMod 37).val, ?_⟩
  intro x ⟨m, hm⟩ hsum
  rw [sum_a37] at hsum
  have hx0_lt : (x 0 : ZMod 37).val < 37 := ZMod.val_lt _
  have hx0_ne : (x 0 : ZMod 37).val ≠ 0 := fun h => Units.ne_zero (x 0) ((ZMod.val_eq_zero _).mp h)
  have hx1_lt : (x 1 : ZMod 37).val < 37 := ZMod.val_lt _
  have hx1_ne : (x 1 : ZMod 37).val ≠ 0 := fun h => Units.ne_zero (x 1) ((ZMod.val_eq_zero _).mp h)
  have hx2_lt : (x 2 : ZMod 37).val < 37 := ZMod.val_lt _
  have hx2_ne : (x 2 : ZMod 37).val ≠ 0 := fun h => Units.ne_zero (x 2) ((ZMod.val_eq_zero _).mp h)
  have hz_eq : (7 * (x 0 : ZMod 37).val + 20 * (x 1 : ZMod 37).val) % 37 = (x 2 : ZMod 37).val := by
    have hcast : ((7 * (x 0 : ZMod 37).val + 20 * (x 1 : ZMod 37).val : ℕ) : ZMod 37) =
        (x 2 : ZMod 37) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
      have hsub : (7 : ZMod 37) * (x 0 : ZMod 37) + 20 * (x 1 : ZMod 37) - (x 2 : ZMod 37) = 0 := by
        calc (7 : ZMod 37) * (x 0 : ZMod 37) + 20 * (x 1 : ZMod 37) - (x 2 : ZMod 37)
            = 7 * (x 0 : ZMod 37) + 20 * (x 1 : ZMod 37) + (-1 : ZMod 37) * (x 2 : ZMod 37) := by
              ring
          _ = 0 := hsum
      exact sub_eq_zero.mp hsub
    have hval := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast] at hval
  let fx : Fin 36 := ⟨(x 0 : ZMod 37).val - 1, by omega⟩
  let fy : Fin 36 := ⟨(x 1 : ZMod 37).val - 1, by omega⟩
  have hv := col37Val_valid fx fy
  have hfx : fx.val + 1 = (x 0 : ZMod 37).val := by simp [fx]; omega
  have hfy : fy.val + 1 = (x 1 : ZMod 37).val := by simp [fy]; omega
  simp only [hfx, hfy, hz_eq] at hv
  have hc0 : col37Val (x 0 : ZMod 37).val = m := hm 0
  have hc1 : col37Val (x 1 : ZMod 37).val = m := hm 1
  have hc2 : col37Val (x 2 : ZMod 37).val = m := hm 2
  rcases hv with h0 | h1 | h2
  · exact hx2_ne h0
  · exact h1 (hc0.trans hc1.symm)
  · exact h2 (hc0.trans hc2.symm)

/-! ## Part 3: Low-Arity Bounds (`f(1) = 1`, `f(2) = 3`), `p`-adic Subset-Product Lifting, and Localization -/

/-- Exact match to `Green21.RadoCondition` in `FormalConjectures/GreensOpenProblems/21.lean`. -/
def RadoCondition {k : ℕ} (a : Fin k → ℤ) : Prop :=
  ∃ I : Finset (Fin k), I.Nonempty ∧ ∑ i ∈ I, a i = 0

/-- Exact match to `Green21.minColours` in `FormalConjectures/GreensOpenProblems/21.lean`. -/
noncomputable def minColours {k : ℕ} (a : Fin k → ℤ) : ℕ :=
  sInf {r | ∃ col : ℕ → Fin r, ∀ x : Fin k → ℕ, (∀ i, 0 < x i) →
    (∀ i j, col (x i) = col (x j)) → ∑ i, a i * x i ≠ 0}

/-- Fixed-arity Fox–Kleitman prime-modulus boundedness in arity `k` with `r` colours. -/
def FoxKleitmanModularArity (k r : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ a : Fin k → ℤ,
    (∀ I : Finset (Fin k), (p : ℤ) ∣ ∑ i ∈ I, a i → I = ∅) →
    ∃ col : (ZMod p)ˣ → Fin r, ∀ x : Fin k → (ZMod p)ˣ,
      (∀ i j, col (x i) = col (x j)) → ∑ i, (a i : ZMod p) * (x i : ZMod p) ≠ 0

/-- Fixed-arity integer Rado boundedness in arity `k`. -/
def ArityRadoBounded (k : ℕ) : Prop :=
  ∃ B_k : ℕ, ∀ a : Fin k → ℤ, ¬ RadoCondition a → minColours a ≤ B_k

/-- Exact fixed-arity unboundedness predicate matching `Green21.unbounded_32` (at `k = 32`)
in `LynnAnalytics/Green21-Palomar/Challenge.lean` (`PALOMAR-2026-12-14-000057`). -/
def UnboundedArity (k : ℕ) : Prop :=
  ∀ r : ℕ, ∃ a : Fin k → ℤ, ¬ RadoCondition a ∧ r < minColours a

/-- Exact match to `Green21.green_21` in `FormalConjectures/GreensOpenProblems/21.lean`. -/
def Green21Statement : Prop :=
  ∃ B : ℕ → ℕ, ∀ (k : ℕ) (a : Fin k → ℤ), ¬ RadoCondition a → minColours a ≤ B k

/-- Exact match to `Green21.green_21.variants.fox_kleitman_modular` in `21.lean`. -/
def FoxKleitmanModularStatement : Prop :=
  ∃ f : ℕ → ℕ, ∀ (k p : ℕ), 0 < k → p.Prime → ∀ a : Fin k → ℤ,
    (∀ I : Finset (Fin k), (p : ℤ) ∣ ∑ i ∈ I, a i → I = ∅) →
    ∃ col : (ZMod p)ˣ → Fin (f k), ∀ x : Fin k → (ZMod p)ˣ,
      (∀ i j, col (x i) = col (x j)) → ∑ i, (a i : ZMod p) * (x i : ZMod p) ≠ 0

/-- Exact sharp `k = 3` lower bound `8 ≤ r` in upstream predicate form. -/
theorem fox_kleitman_modular_three_lower_bound_eight (r : ℕ)
    (hr : FoxKleitmanModularArity 3 r) : 8 ≤ r := by
  by_contra hlt
  have hle7 : r ≤ 7 := by omega
  have ha37_up : ∀ I : Finset (Fin 3), (37 : ℤ) ∣ ∑ i ∈ I, a37 i → I = ∅ := by
    intro I hdvd
    by_contra hne
    exact a37_non_rado I (Finset.ne_empty_iff_nonempty.mp hne) hdvd
  obtain ⟨col, hcol⟩ := hr 37 (by decide) a37 ha37_up
  let col7 : (ZMod 37)ˣ → Fin 7 := fun u => ⟨(col u).val, lt_of_lt_of_le (col u).isLt hle7⟩
  apply green_21_fox_kleitman_modular_c37_lower
  refine ⟨col7, fun x ⟨m, hm⟩ => hcol x (fun i j => ?_)⟩
  exact Fin.ext (by
    have hi := congrArg Fin.val (hm i)
    have hj := congrArg Fin.val (hm j)
    exact hi.trans hj.symm)

/-- Unconditional `k = 1` prime-modulus bound: `1` colour suffices for every prime `p`. -/
theorem fox_kleitman_modular_arity_one : FoxKleitmanModularArity 1 1 := by
  intro p hp a ha
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨fun _ => 0, fun x _ hsum => ?_⟩
  simp only [Fin.sum_univ_one] at hsum
  have ha0_ne : (a 0 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : (p : ℤ) ∣ a 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (a 0) p).mp h0
    have hemp : ({0} : Finset (Fin 1)) = ∅ := ha {0} (by simpa using hdvd)
    exact (Finset.singleton_nonempty (0 : Fin 1)).ne_empty hemp
  exact Units.ne_zero (x 0) ((mul_eq_zero.mp hsum).resolve_left ha0_ne)

private def pick3 (c₁ c₂ : Fin 3) : Fin 3 :=
  if c₁.val ≠ 0 ∧ c₂.val ≠ 0 then ⟨0, by omega⟩
  else if c₁.val ≠ 1 ∧ c₂.val ≠ 1 then ⟨1, by omega⟩
  else ⟨2, by omega⟩

private lemma pick3_ne (c₁ c₂ : Fin 3) : pick3 c₁ c₂ ≠ c₁ ∧ pick3 c₁ c₂ ≠ c₂ := by
  have h1 : c₁.val < 3 := c₁.isLt
  have h2 : c₂.val < 3 := c₂.isLt
  unfold pick3
  split_ifs with ha hb
  · constructor <;> intro h <;> have hv := congrArg Fin.val h <;> simp at hv <;> omega
  · constructor <;> intro h <;> have hv := congrArg Fin.val h <;> simp at hv <;> omega
  · constructor <;> intro h <;> have hv := congrArg Fin.val h <;> simp at hv <;> omega

private def greedyCol {n : ℕ} (τ : Fin n ≃ Fin n) (k : ℕ) : Fin 3 :=
  if hk : k < n then
    let c₁ : Fin 3 :=
      if _h1 : (τ ⟨k, hk⟩).val < k then
        greedyCol τ (τ ⟨k, hk⟩).val
      else 0
    let c₂ : Fin 3 :=
      if _h2 : (τ.symm ⟨k, hk⟩).val < k then
        greedyCol τ (τ.symm ⟨k, hk⟩).val
      else 0
    pick3 c₁ c₂
  else 0
termination_by k

private lemma greedyCol_step {n : ℕ} (τ : Fin n ≃ Fin n) (i : Fin n) :
    greedyCol τ i.val =
      pick3
        (if (τ i).val < i.val then greedyCol τ (τ i).val else 0)
        (if (τ.symm i).val < i.val then greedyCol τ (τ.symm i).val else 0) := by
  conv_lhs => rw [greedyCol]
  simp [i.isLt]

private lemma exists_three_colouring_of_fixed_point_free_equiv {n : ℕ}
    (τ : Fin n ≃ Fin n) (hfp : ∀ i : Fin n, τ i ≠ i) :
    ∃ col : Fin n → Fin 3, ∀ i : Fin n, col i ≠ col (τ i) := by
  refine ⟨fun i => greedyCol τ i.val, fun i => ?_⟩
  dsimp only
  have hne_val : (τ i).val ≠ i.val := fun h => hfp i (Fin.ext h)
  rcases lt_or_gt_of_ne hne_val with hlt | hgt
  · rw [greedyCol_step τ i]
    simp only [hlt, ↓reduceIte]
    exact (pick3_ne _ _).1
  · have hsymm : τ.symm (τ i) = i := τ.symm_apply_apply i
    intro heq
    have hstep := greedyCol_step τ (τ i)
    rw [hsymm] at hstep
    simp only [hgt, ↓reduceIte] at hstep
    exact (pick3_ne _ _).2 (hstep.symm.trans heq.symm)

/--
Unconditional `k = 2` prime-modulus upper bound (`f(2) ≤ 3`): for every prime `p` and every
`2`-variable equation `a_0 x_0 + a_1 x_1 ≡ 0 (mod p)` failing the modular Rado condition, `3`
colours suffice on `(ZMod p)ˣ` (`decide`-free universal proof).
-/
theorem fox_kleitman_modular_arity_two : FoxKleitmanModularArity 2 3 := by
  intro p hp a ha
  have : Fact p.Prime := ⟨hp⟩
  have ha0_ne : (a 0 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : (p : ℤ) ∣ a 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (a 0) p).mp h0
    have hemp : ({0} : Finset (Fin 2)) = ∅ := ha {0} (by simpa using hdvd)
    exact (Finset.singleton_nonempty (0 : Fin 2)).ne_empty hemp
  have ha1_ne : (a 1 : ZMod p) ≠ 0 := by
    intro h1
    have hdvd : (p : ℤ) ∣ a 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (a 1) p).mp h1
    have hemp : ({1} : Finset (Fin 2)) = ∅ := ha {1} (by simpa using hdvd)
    exact (Finset.singleton_nonempty (1 : Fin 2)).ne_empty hemp
  have ha01_ne : (a 0 : ZMod p) + (a 1 : ZMod p) ≠ 0 := by
    intro h01
    have hcast : ((a 0 + a 1 : ℤ) : ZMod p) = 0 := by simpa using h01
    have hdvd : (p : ℤ) ∣ (a 0 + a 1) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (a 0 + a 1) p).mp hcast
    have huniv_sum : ∑ i ∈ (Finset.univ : Finset (Fin 2)), a i = a 0 + a 1 :=
      Fin.sum_univ_two a
    have hemp : (Finset.univ : Finset (Fin 2)) = ∅ := ha Finset.univ (by rwa [huniv_sum])
    exact Finset.univ_nonempty.ne_empty hemp
  let z : ZMod p := -(a 1 : ZMod p)⁻¹ * (a 0 : ZMod p)
  have hz_ne : z ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero ha1_ne)) ha0_ne
  let r : (ZMod p)ˣ := Units.mk0 z hz_ne
  have hr_ne_one : r ≠ 1 := by
    intro hr1
    have hval : z = 1 := congrArg Units.val hr1
    have hmul : (a 1 : ZMod p) * z = (a 1 : ZMod p) * 1 := congrArg ((a 1 : ZMod p) * ·) hval
    have hsimp : (a 1 : ZMod p) * z = -(a 0 : ZMod p) := by
      dsimp only [z]
      calc (a 1 : ZMod p) * (-(a 1 : ZMod p)⁻¹ * (a 0 : ZMod p))
          = -((a 1 : ZMod p) * (a 1 : ZMod p)⁻¹) * (a 0 : ZMod p) := by ring
        _ = -1 * (a 0 : ZMod p) := by rw [mul_inv_cancel₀ ha1_ne]
        _ = -(a 0 : ZMod p) := by ring
    rw [hsimp, mul_one] at hmul
    apply ha01_ne
    calc (a 0 : ZMod p) + (a 1 : ZMod p)
        = (a 0 : ZMod p) + (-(a 0 : ZMod p)) := by rw [← hmul]
      _ = 0 := by ring
  let σ : (ZMod p)ˣ ≃ (ZMod p)ˣ :=
    { toFun := fun u => r * u
      invFun := fun u => r⁻¹ * u
      left_inv := fun u => inv_mul_cancel_left r u
      right_inv := fun u => mul_inv_cancel_left r u }
  have hσ_fp : ∀ u : (ZMod p)ˣ, σ u ≠ u := by
    intro u hu
    have : r * u = 1 * u := by simpa [σ] using hu
    exact hr_ne_one (mul_right_cancel this)
  let eU : (ZMod p)ˣ ≃ Fin (Fintype.card (ZMod p)ˣ) := Fintype.equivFin (ZMod p)ˣ
  let τ : Fin (Fintype.card (ZMod p)ˣ) ≃ Fin (Fintype.card (ZMod p)ˣ) :=
    (eU.symm.trans σ).trans eU
  have hτ_fp : ∀ i : Fin (Fintype.card (ZMod p)ˣ), τ i ≠ i := by
    intro i hi
    have h1 : eU (σ (eU.symm i)) = eU (eU.symm i) := by
      simpa [τ] using hi
    exact hσ_fp (eU.symm i) (eU.injective h1)
  obtain ⟨colFin, hcolFin⟩ := exists_three_colouring_of_fixed_point_free_equiv τ hτ_fp
  refine ⟨fun u => colFin (eU u), fun x hmono hsum => ?_⟩
  rw [Fin.sum_univ_two] at hsum
  have hx1_val : (x 1 : ZMod p) = z * (x 0 : ZMod p) := by
    have h1 : (a 1 : ZMod p) * (x 1 : ZMod p) = -((a 0 : ZMod p) * (x 0 : ZMod p)) := by
      calc (a 1 : ZMod p) * (x 1 : ZMod p)
          = ((a 0 : ZMod p) * (x 0 : ZMod p) + (a 1 : ZMod p) * (x 1 : ZMod p)) -
              (a 0 : ZMod p) * (x 0 : ZMod p) := by ring
        _ = 0 - (a 0 : ZMod p) * (x 0 : ZMod p) := by rw [hsum]
        _ = -((a 0 : ZMod p) * (x 0 : ZMod p)) := by ring
    calc (x 1 : ZMod p)
        = ((a 1 : ZMod p)⁻¹ * (a 1 : ZMod p)) * (x 1 : ZMod p) := by
          rw [inv_mul_cancel₀ ha1_ne, one_mul]
      _ = (a 1 : ZMod p)⁻¹ * ((a 1 : ZMod p) * (x 1 : ZMod p)) := by ring
      _ = (a 1 : ZMod p)⁻¹ * (-((a 0 : ZMod p) * (x 0 : ZMod p))) := by rw [h1]
      _ = z * (x 0 : ZMod p) := by dsimp only [z]; ring
  have hx1_eq : x 1 = σ (x 0) := by
    apply Units.ext
    simpa [σ, r] using hx1_val
  have hτ_apply : τ (eU (x 0)) = eU (x 1) := by
    simp [τ, hx1_eq]
  have hcol_ne : colFin (eU (x 0)) ≠ colFin (eU (x 1)) := by
    simpa [hτ_apply] using hcolFin (eU (x 0))
  exact hcol_ne (hmono 0 1)

def a2_7 : Fin 2 → ℤ := ![1, -2]

theorem a2_7_non_rado :
    ∀ I : Finset (Fin 2), (7 : ℤ) ∣ ∑ i ∈ I, a2_7 i → I = ∅ := by
  decide

/-- Sharp `k = 2` lower bound (`3 ≤ f(2)`): `x_0 - 2 x_1 ≡ 0 (mod 7)` induces the odd multiplicative
3-cycle `{1, 2, 4}` in `(ZMod 7)ˣ`, ruling out `< 3` colours. -/
theorem fox_kleitman_modular_two_lower_bound_three (r : ℕ)
    (hr : FoxKleitmanModularArity 2 r) : 3 ≤ r := by
  by_contra hlt
  have hle2 : r ≤ 2 := by omega
  obtain ⟨col, hcol⟩ := hr 7 (by decide) a2_7 a2_7_non_rado
  let col2 : (ZMod 7)ˣ → Fin 2 := fun u => ⟨(col u).val, lt_of_lt_of_le (col u).isLt hle2⟩
  have hcol2 : ∀ x : Fin 2 → (ZMod 7)ˣ,
      (∀ i j, col2 (x i) = col2 (x j)) → ∑ i, (a2_7 i : ZMod 7) * (x i : ZMod 7) ≠ 0 := by
    intro x hmono
    refine hcol x (fun i j => Fin.ext ?_)
    have hv : (col2 (x i)).val = (col2 (x j)).val := congrArg Fin.val (hmono i j)
    exact hv
  let w1 : (ZMod 7)ˣ := Units.mk0 (1 : ZMod 7) (by decide)
  let w2 : (ZMod 7)ˣ := Units.mk0 (2 : ZMod 7) (by decide)
  let w4 : (ZMod 7)ˣ := Units.mk0 (4 : ZMod 7) (by decide)
  have hsol21 : ∑ i : Fin 2, (a2_7 i : ZMod 7) * (![w2, w1] i : ZMod 7) = 0 := by
    simp [Fin.sum_univ_two, a2_7, w1, w2]
  have hsol42 : ∑ i : Fin 2, (a2_7 i : ZMod 7) * (![w4, w2] i : ZMod 7) = 0 := by
    simp [Fin.sum_univ_two, a2_7, w2, w4]; decide
  have hsol14 : ∑ i : Fin 2, (a2_7 i : ZMod 7) * (![w1, w4] i : ZMod 7) = 0 := by
    simp [Fin.sum_univ_two, a2_7, w1, w4]; decide
  have hne21 : col2 w2 ≠ col2 w1 := fun heq =>
    hcol2 ![w2, w1] (fun i j => by fin_cases i <;> fin_cases j <;> simp [heq]) hsol21
  have hne42 : col2 w4 ≠ col2 w2 := fun heq =>
    hcol2 ![w4, w2] (fun i j => by fin_cases i <;> fin_cases j <;> simp [heq]) hsol42
  have hne14 : col2 w1 ≠ col2 w4 := fun heq =>
    hcol2 ![w1, w4] (fun i j => by fin_cases i <;> fin_cases j <;> simp [heq]) hsol14
  have hv1 : (col2 w1).val < 2 := (col2 w1).isLt
  have hv2 : (col2 w2).val < 2 := (col2 w2).isLt
  have hv4 : (col2 w4).val < 2 := (col2 w4).isLt
  have hne21' : (col2 w2).val ≠ (col2 w1).val := fun h => hne21 (Fin.ext h)
  have hne42' : (col2 w4).val ≠ (col2 w2).val := fun h => hne42 (Fin.ext h)
  have hne14' : (col2 w1).val ≠ (col2 w4).val := fun h => hne14 (Fin.ext h)
  omega

theorem not_fox_kleitman_modular_arity_two_two : ¬ FoxKleitmanModularArity 2 2 :=
  fun h => absurd (fox_kleitman_modular_two_lower_bound_three 2 h) (by omega)

private def factAux : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * factAux n

private lemma factAux_pos : ∀ n : ℕ, 0 < factAux n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (factAux_pos n)

private lemma dvd_factAux : ∀ {k n : ℕ}, 0 < k → k ≤ n → k ∣ factAux n
  | _, 0, hk, hle => absurd (lt_of_lt_of_le hk hle) (Nat.not_lt_zero 0)
  | k, n + 1, hk, hle => by
    rcases Nat.of_le_succ hle with hlt | rfl
    · exact dvd_mul_of_dvd_right (dvd_factAux hk hlt) (n + 1)
    · exact dvd_mul_right (n + 1) (factAux n)

private lemma exists_prime_ge (n : ℕ) : ∃ p : ℕ, n ≤ p ∧ p.Prime := by
  let M := factAux n + 1
  have hM1 : M ≠ 1 := by
    have := factAux_pos n
    omega
  refine ⟨M.minFac, ?_, Nat.minFac_prime hM1⟩
  by_contra hlt
  have hle : M.minFac ≤ n := by omega
  have hp : M.minFac.Prime := Nat.minFac_prime hM1
  have hd1 : M.minFac ∣ factAux n := dvd_factAux hp.pos hle
  have hd2 : M.minFac ∣ factAux n + 1 := Nat.minFac_dvd M
  have hd_one : M.minFac ∣ 1 := (Nat.dvd_add_right hd1).mp hd2
  exact hp.ne_one (Nat.eq_one_of_dvd_one hd_one)

private def pVal (p n : ℕ) : ℕ :=
  if h : 1 < p ∧ 0 < n ∧ p ∣ n then
    have : n / p < n := Nat.div_lt_self h.2.1 h.1
    pVal p (n / p) + 1
  else 0
termination_by n

private def pFree (p n : ℕ) : ℕ :=
  if h : 1 < p ∧ 0 < n ∧ p ∣ n then
    have : n / p < n := Nat.div_lt_self h.2.1 h.1
    pFree p (n / p)
  else n
termination_by n

private lemma pFree_not_dvd {p n : ℕ} (hp : 1 < p) (hn : 0 < n) : ¬ p ∣ pFree p n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [pFree]
    split_ifs with h
    · have hdiv_lt : n / p < n := Nat.div_lt_self h.2.1 h.1
      have hdiv_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd h.2.1 h.2.2) (by omega)
      exact ih (n / p) hdiv_lt hdiv_pos
    · intro hdvd
      exact h ⟨hp, hn, hdvd⟩

private lemma pVal_pFree_eq (p n : ℕ) : p ^ pVal p n * pFree p n = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [pVal, pFree]
    split_ifs with h
    · have hdiv_lt : n / p < n := Nat.div_lt_self h.2.1 h.1
      calc p ^ (pVal p (n / p) + 1) * pFree p (n / p)
          = p * (p ^ pVal p (n / p) * pFree p (n / p)) := by ring
        _ = p * (n / p) := by rw [ih (n / p) hdiv_lt]
        _ = n := Nat.mul_div_cancel' h.2.2
    · simp

private lemma natCast_pFree_ne_zero {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    ((pFree p n : ℕ) : ZMod p) ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  intro h0
  have hv := congrArg ZMod.val h0
  rw [ZMod.val_natCast, ZMod.val_zero] at hv
  exact pFree_not_dvd hp.one_lt hn (Nat.dvd_of_mod_eq_zero hv)

private def pUnit (p : ℕ) (hp : p.Prime) (n : ℕ) : (ZMod p)ˣ :=
  letI : Fact p.Prime := ⟨hp⟩
  if hn : 0 < n then
    Units.mk0 ((pFree p n : ℕ) : ZMod p) (natCast_pFree_ne_zero hp hn)
  else 1

private lemma exists_min_fin : ∀ {k : ℕ}, 0 < k → ∀ g : Fin k → ℕ,
    ∃ i₀ : Fin k, ∀ i : Fin k, g i₀ ≤ g i
  | 0, hk, _ => absurd hk (Nat.not_lt_zero 0)
  | 1, _, _ => ⟨0, fun i => by fin_cases i; exact le_refl _⟩
  | n + 2, _, g => by
    obtain ⟨j₀, hj₀⟩ := exists_min_fin (Nat.succ_pos n) (fun j : Fin (n + 1) => g j.succ)
    by_cases hle : g 0 ≤ g j₀.succ
    · exact ⟨0, fun i => Fin.cases (le_refl _) (fun j => le_trans hle (hj₀ j)) i⟩
    · exact ⟨j₀.succ, fun i => Fin.cases (Nat.le_of_not_le hle) (fun j => hj₀ j) i⟩

private lemma natAbs_sum_le {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℤ) :
    (∑ x ∈ s, f x).natAbs ≤ ∑ x ∈ s, (f x).natAbs := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact le_trans (Int.natAbs_add_le (f x) (∑ y ∈ s, f y)) (Nat.add_le_add_left ih _)

private lemma dvd_natAbs_of_natCast_dvd {p : ℕ} {z : ℤ} (h : (p : ℤ) ∣ z) : p ∣ z.natAbs := by
  rcases h with ⟨c, rfl⟩
  exact ⟨c.natAbs, by rw [Int.natAbs_mul, Int.natAbs_natCast]⟩

private lemma minColours_zero (a : Fin 0 → ℤ) : minColours a = 0 := by
  have hemp : {r | ∃ col : ℕ → Fin r, ∀ x : Fin 0 → ℕ, (∀ i, 0 < x i) →
      (∀ i j, col (x i) = col (x j)) → ∑ i, a i * x i ≠ 0} = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
    exact fun col h => h (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (by simp)
  rw [minColours, hemp, Nat.sInf_empty]

/--
**`p`-adic Subset-Product Lifting Theorem (Fixed Arity `K`)**:
If prime-modular Rado boundedness holds with `f(m)` colours for all `1 ≤ m ≤ K`, then every
`K`-variable integer equation failing `RadoCondition` has integer Rado chromatic number bounded by
`∏_{∅ ≠ I ⊆ Fin K} f(|I|)`.
-/
theorem bounded_arity_modular_implies_rado (K : ℕ) (f : ℕ → ℕ)
    (hf : ∀ m : ℕ, 1 ≤ m → m ≤ K → FoxKleitmanModularArity m (f m))
    (a : Fin K → ℤ) (ha : ¬ RadoCondition a) :
    minColours a ≤ Fintype.card (∀ s : {I : Finset (Fin K) // I.Nonempty}, Fin (f s.1.card)) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · rw [minColours_zero]
    exact Nat.zero_le _
  · obtain ⟨p, hp_ge, hp⟩ := exists_prime_ge ((∑ i : Fin K, (a i).natAbs) + 2)
    have : Fact p.Prime := ⟨hp⟩
    have ha_mod : ∀ I : Finset (Fin K), (p : ℤ) ∣ ∑ i ∈ I, a i → I = ∅ := by
      intro I hdvd
      by_contra hne
      have hI_ne : I.Nonempty := Finset.ne_empty_iff_nonempty.mp hne
      have hsum_ne : ∑ i ∈ I, a i ≠ 0 := fun h0 => ha ⟨I, hI_ne, h0⟩
      have habs_pos : 0 < (∑ i ∈ I, a i).natAbs := Int.natAbs_pos.mpr hsum_ne
      have hp_le : p ≤ (∑ i ∈ I, a i).natAbs :=
        Nat.le_of_dvd habs_pos (dvd_natAbs_of_natCast_dvd hdvd)
      have hle1 : (∑ i ∈ I, a i).natAbs ≤ ∑ i ∈ I, (a i).natAbs := natAbs_sum_le I a
      have hle2 : ∑ i ∈ I, (a i).natAbs ≤ ∑ i : Fin K, (a i).natAbs :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ I)
      omega
    let es : ∀ s : {I : Finset (Fin K) // I.Nonempty}, Fin s.1.card ≃ s.1 :=
      fun s => (Fintype.equivFinOfCardEq (Fintype.card_coe s.1)).symm
    let emb : ∀ s : {I : Finset (Fin K) // I.Nonempty}, Fin s.1.card ↪ Fin K :=
      fun s => ⟨fun j => (es s j).1, fun j₁ j₂ h => (es s).injective (Subtype.ext h)⟩
    have hsub_exists : ∀ s : {I : Finset (Fin K) // I.Nonempty},
        ∃ col_s : (ZMod p)ˣ → Fin (f s.1.card), ∀ y : Fin s.1.card → (ZMod p)ˣ,
          (∀ j₁ j₂, col_s (y j₁) = col_s (y j₂)) →
            ∑ j : Fin s.1.card, ((a (emb s j) : ℤ) : ZMod p) * (y j : ZMod p) ≠ 0 := by
      intro s
      have hm1 : 1 ≤ s.1.card := Nat.succ_le_of_lt (Finset.card_pos.mpr s.2)
      have hmK : s.1.card ≤ K := le_trans (Finset.card_le_univ s.1) (by simp)
      refine hf s.1.card hm1 hmK p hp (fun j => a (emb s j)) ?_
      intro J hdvd
      have hmap_sum : ∑ j ∈ J, a (emb s j) = ∑ i ∈ J.map (emb s), a i :=
        (Finset.sum_map J (emb s) a).symm
      rw [hmap_sum] at hdvd
      exact Finset.map_eq_empty.mp (ha_mod (J.map (emb s)) hdvd)
    choose col_s hcol_s using hsub_exists
    let BK := Fintype.card (∀ s : {I : Finset (Fin K) // I.Nonempty}, Fin (f s.1.card))
    let eB := Fintype.equivFin (∀ s : {I : Finset (Fin K) // I.Nonempty}, Fin (f s.1.card))
    have hmem : BK ∈ {r | ∃ col : ℕ → Fin r, ∀ x : Fin K → ℕ, (∀ i, 0 < x i) →
        (∀ i j, col (x i) = col (x j)) → ∑ i, a i * x i ≠ 0} := by
      refine ⟨fun n => eB (fun s => col_s s (pUnit p hp n)), ?_⟩
      intro x hx hmono hsum
      obtain ⟨i₀, hi₀⟩ := exists_min_fin hK (fun i => pVal p (x i))
      let vmin := pVal p (x i₀)
      let I₀ : Finset (Fin K) := Finset.univ.filter (fun i => pVal p (x i) = vmin)
      have hI₀ : I₀.Nonempty := ⟨i₀, by simp [I₀, vmin]⟩
      let s₀ : {I : Finset (Fin K) // I.Nonempty} := ⟨I₀, hI₀⟩
      let q : Fin K → ℕ := fun i => p ^ (pVal p (x i) - vmin) * pFree p (x i)
      have hxq : ∀ i : Fin K, x i = p ^ vmin * q i := by
        intro i
        have hle : vmin ≤ pVal p (x i) := hi₀ i
        calc x i = p ^ pVal p (x i) * pFree p (x i) := (pVal_pFree_eq p (x i)).symm
          _ = p ^ (vmin + (pVal p (x i) - vmin)) * pFree p (x i) := by rw [Nat.add_sub_of_le hle]
          _ = p ^ vmin * q i := by simp only [q, pow_add, mul_assoc]
      have hfactor : ∑ i : Fin K, a i * (x i : ℤ) =
          (p : ℤ) ^ vmin * ∑ i : Fin K, a i * (q i : ℤ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hxq i, Nat.cast_mul, Nat.cast_pow]
        ring
      rw [hfactor] at hsum
      have hp_pow_ne : ((p : ℤ) ^ vmin) ≠ 0 :=
        pow_ne_zero vmin (Nat.cast_ne_zero.mpr hp.ne_zero)
      have hq_sum : ∑ i : Fin K, a i * (q i : ℤ) = 0 :=
        (mul_eq_zero.mp hsum).resolve_left hp_pow_ne
      have hmod_sum : ∑ i : Fin K, (a i : ZMod p) * (q i : ZMod p) = 0 := by
        have hcast := congrArg (Int.cast : ℤ → ZMod p) hq_sum
        simpa using hcast
      have hsub_zero : ∑ i ∈ I₀, (a i : ZMod p) * (q i : ZMod p) =
          ∑ i : Fin K, (a i : ZMod p) * (q i : ZMod p) := by
        refine Finset.sum_subset (Finset.subset_univ I₀) fun i _ hi_not => ?_
        have hne_v : pVal p (x i) ≠ vmin := by
          intro heq
          exact hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)
        have hgt : 0 < pVal p (x i) - vmin := by
          have := hi₀ i
          omega
        have hq_dvd : p ∣ q i := by
          refine dvd_mul_of_dvd_left ?_ (pFree p (x i))
          rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hgt) with ⟨t, ht⟩
          rw [ht, pow_succ']
          exact dvd_mul_right p (p ^ t)
        rcases hq_dvd with ⟨k', hk'⟩
        have hqz : (q i : ZMod p) = 0 := by
          rw [hk', Nat.cast_mul, CharP.cast_eq_zero (ZMod p) p, zero_mul]
        rw [hqz, mul_zero]
      rw [← hsub_zero] at hmod_sum
      have hI₀_eq : Finset.univ.map (emb s₀) = I₀ := by
        ext i
        simp only [Finset.mem_map, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, rfl⟩
          exact (es s₀ j).2
        · intro hi
          refine ⟨(es s₀).symm ⟨i, hi⟩, ?_⟩
          change ((es s₀) ((es s₀).symm ⟨i, hi⟩)).1 = i
          rw [Equiv.apply_symm_apply]
      rw [← hI₀_eq, Finset.sum_map] at hmod_sum
      have hunit_sum : ∑ j : Fin s₀.1.card,
          (a (emb s₀ j) : ZMod p) * (pUnit p hp (x (emb s₀ j)) : ZMod p) = 0 := by
        rw [← hmod_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        have hj_mem : emb s₀ j ∈ I₀ := (es s₀ j).2
        have hv_eq : pVal p (x (emb s₀ j)) = vmin := (Finset.mem_filter.mp hj_mem).2
        have hq_eq : q (emb s₀ j) = pFree p (x (emb s₀ j)) := by
          simp [q, hv_eq]
        have hpos_j : 0 < x (emb s₀ j) := hx (emb s₀ j)
        simp [pUnit, hpos_j, hq_eq]
      have hy_mono : ∀ j₁ j₂ : Fin s₀.1.card,
          col_s s₀ (pUnit p hp (x (emb s₀ j₁))) = col_s s₀ (pUnit p hp (x (emb s₀ j₂))) := by
        intro j₁ j₂
        have heq_fn := eB.injective (hmono (emb s₀ j₁) (emb s₀ j₂))
        exact congrFun heq_fn s₀
      exact hcol_s s₀ (fun j => pUnit p hp (x (emb s₀ j))) hy_mono hunit_sum
    exact Nat.sInf_le hmem

/--
**All-Arity Implication (`fox_kleitman_modular → green_21`)**:
The all-`k` Fox–Kleitman modular Rado statement implies Rado's integer boundedness conjecture.
-/
theorem fox_kleitman_modular_implies_green_21 :
    FoxKleitmanModularStatement → Green21Statement := by
  rintro ⟨f, hf⟩
  refine ⟨fun K => Fintype.card (∀ s : {I : Finset (Fin K) // I.Nonempty}, Fin (f s.1.card)), ?_⟩
  intro K a ha
  exact bounded_arity_modular_implies_rado K f
    (fun m hm1 _ p hp a' ha' => hf m p (by omega) hp a' ha') a ha

/--
**Contrapositive Transfer**:
Any disproof of `green_21` (matching `Green21.green_21` in upstream PR `#10543`) refutes the all-`k`
formalization `green_21.variants.fox_kleitman_modular`.
-/
theorem not_fox_kleitman_modular_of_not_green_21 :
    ¬ Green21Statement → ¬ FoxKleitmanModularStatement :=
  mt fox_kleitman_modular_implies_green_21

theorem unbounded_arity_iff_not_arity_rado_bounded (k : ℕ) :
    UnboundedArity k ↔ ¬ ArityRadoBounded k := by
  constructor
  · rintro hunb ⟨Bk, hBk⟩
    obtain ⟨a, ha, hlt⟩ := hunb Bk
    exact Nat.not_lt.mpr (hBk a ha) hlt
  · intro hnot r
    by_contra hno
    apply hnot
    refine ⟨r, fun a ha => ?_⟩
    by_contra hgt
    exact hno ⟨a, ha, Nat.lt_of_not_le hgt⟩

theorem green_21_iff_forall_arity :
    Green21Statement ↔ ∀ k : ℕ, ArityRadoBounded k := by
  constructor
  · rintro ⟨B, hB⟩ k
    exact ⟨B k, fun a ha => hB k a ha⟩
  · intro hall
    choose B hB using hall
    exact ⟨B, fun k a ha => hB k a ha⟩

theorem fox_kleitman_modular_iff_forall_arity :
    FoxKleitmanModularStatement ↔ ∀ k : ℕ, 0 < k → ∃ r : ℕ, FoxKleitmanModularArity k r := by
  constructor
  · rintro ⟨f, hf⟩ k hk
    exact ⟨f k, fun p hp a ha => hf k p hk hp a ha⟩
  · intro hall
    let f : ℕ → ℕ := fun k => if hk : 0 < k then Classical.choose (hall k hk) else 0
    refine ⟨f, fun k p hk hp a ha => ?_⟩
    have hspec : FoxKleitmanModularArity k (Classical.choose (hall k hk)) :=
      Classical.choose_spec (hall k hk)
    have hfk : f k = Classical.choose (hall k hk) := by simp [f, hk]
    rw [hfk]
    exact hspec p hp a ha

/-- Unconditional integer Rado boundedness in arity `1` via `p`-adic lifting and `f(1) = 1`. -/
theorem arity_rado_bounded_one : ArityRadoBounded 1 := by
  refine ⟨Fintype.card (∀ s : {I : Finset (Fin 1) // I.Nonempty}, Fin 1), fun a ha => ?_⟩
  exact bounded_arity_modular_implies_rado 1 (fun _ => 1)
    (fun m hm1 hmK => by
      have : m = 1 := by omega
      subst this
      exact fox_kleitman_modular_arity_one) a ha

/-- Unconditional integer Rado boundedness in arity `2` via `p`-adic lifting, `f(1) = 1`, `f(2) = 3`. -/
theorem arity_rado_bounded_two : ArityRadoBounded 2 := by
  let f2 : ℕ → ℕ := fun m => if m = 1 then 1 else 3
  refine ⟨Fintype.card (∀ s : {I : Finset (Fin 2) // I.Nonempty}, Fin (f2 s.1.card)),
    fun a ha => ?_⟩
  refine bounded_arity_modular_implies_rado 2 f2 (fun m hm1 hmK => ?_) a ha
  have hm_cases : m = 1 ∨ m = 2 := by omega
  rcases hm_cases with rfl | rfl
  · simpa [f2] using fox_kleitman_modular_arity_one
  · simpa [f2] using fox_kleitman_modular_arity_two

/--
**Failure Localization from `¬ Green21Statement`**:
Since `f(1) = 1` and `f(2) = 3` hold unconditionally, any disproof of `Green21Statement` forces
prime-modular Rado boundedness to fail at some fixed arity `k₀ ≥ 3`.
-/
theorem exists_failing_modular_arity_ge_three_of_not_green_21
    (hng : ¬ Green21Statement) :
    ∃ k₀ : ℕ, 3 ≤ k₀ ∧ ∀ r : ℕ, ¬ FoxKleitmanModularArity k₀ r := by
  by_contra hno
  apply not_fox_kleitman_modular_of_not_green_21 hng
  rw [fox_kleitman_modular_iff_forall_arity]
  intro k hk
  have hk_cases : k = 1 ∨ k = 2 ∨ 3 ≤ k := by omega
  rcases hk_cases with rfl | rfl | hk3
  · exact ⟨1, fox_kleitman_modular_arity_one⟩
  · exact ⟨3, fox_kleitman_modular_arity_two⟩
  · by_contra hnr
    apply hno
    exact ⟨k, hk3, fun r hr => hnr ⟨r, hr⟩⟩

/--
**Bounded-Range Failure Localization (`3 ≤ k₀ ≤ K`)**:
If integer Rado boundedness fails in arity `K` (equivalently `UnboundedArity K`), then the all-`k`
Fox–Kleitman modular statement is false and prime-modular Rado boundedness already fails at some
fixed arity `3 ≤ k₀ ≤ K`.
-/
theorem exists_failing_modular_arity_le_of_unbounded_arity (K : ℕ)
    (hunb : UnboundedArity K) :
    ¬ FoxKleitmanModularStatement ∧
      ∃ k₀ : ℕ, 3 ≤ k₀ ∧ k₀ ≤ K ∧ ∀ r : ℕ, ¬ FoxKleitmanModularArity k₀ r := by
  have hnotK : ¬ ArityRadoBounded K :=
    (unbounded_arity_iff_not_arity_rado_bounded K).mp hunb
  have hex : ∃ k₀ : ℕ, 3 ≤ k₀ ∧ k₀ ≤ K ∧ ∀ r : ℕ, ¬ FoxKleitmanModularArity k₀ r := by
    by_contra hno
    have hmod_le : ∀ m : ℕ, 1 ≤ m → m ≤ K → ∃ r : ℕ, FoxKleitmanModularArity m r := by
      intro m hm1 hmK
      have hm_cases : m = 1 ∨ m = 2 ∨ 3 ≤ m := by omega
      rcases hm_cases with rfl | rfl | hm3
      · exact ⟨1, fox_kleitman_modular_arity_one⟩
      · exact ⟨3, fox_kleitman_modular_arity_two⟩
      · by_contra hnr
        exact hno ⟨m, hm3, hmK, fun r hr => hnr ⟨r, hr⟩⟩
    let f : ℕ → ℕ := fun m =>
      if hm : 1 ≤ m ∧ m ≤ K then Classical.choose (hmod_le m hm.1 hm.2) else 0
    apply hnotK
    refine ⟨Fintype.card (∀ s : {I : Finset (Fin K) // I.Nonempty}, Fin (f s.1.card)),
      fun a ha => ?_⟩
    refine bounded_arity_modular_implies_rado K f (fun m hm1 hmK => ?_) a ha
    have hm : 1 ≤ m ∧ m ≤ K := ⟨hm1, hmK⟩
    have hspec : FoxKleitmanModularArity m (Classical.choose (hmod_le m hm.1 hm.2)) :=
      Classical.choose_spec (hmod_le m hm.1 hm.2)
    have hfm : f m = Classical.choose (hmod_le m hm.1 hm.2) := by simp [f, hm1, hmK]
    rwa [hfm]
  refine ⟨?_, hex⟩
  rcases hex with ⟨k₀, hk3, _, hfail⟩
  rw [fox_kleitman_modular_iff_forall_arity]
  intro hall
  obtain ⟨r, hr⟩ := hall k₀ (by omega)
  exact hfail r hr

/--
**Direct Bridge to `PALOMAR-2026-12-14-000057` (`LynnAnalytics/Green21-Palomar`, `Green21.unbounded_32`)**:
Takes the exact theorem signature of `Green21.unbounded_32` from `Challenge.lean` (`k = 32`) and
deduces both `¬ FoxKleitmanModularStatement` and the sharp failure-arity localization `3 ≤ k₀ ≤ 32`.
-/
theorem palomar_unbounded_32_implies_modular_failure_between_3_and_32
    (hunb32 : ∀ r : ℕ, ∃ a : Fin 32 → ℤ, ¬ RadoCondition a ∧ r < minColours a) :
    ¬ FoxKleitmanModularStatement ∧
      ∃ k₀ : ℕ, 3 ≤ k₀ ∧ k₀ ≤ 32 ∧ ∀ r : ℕ, ¬ FoxKleitmanModularArity k₀ r :=
  exists_failing_modular_arity_le_of_unbounded_arity 32 hunb32

#print axioms a7_non_rado
#print axioms a37_non_rado
#print axioms green_21_fox_kleitman_modular_c7_lower
#print axioms green_21_fox_kleitman_modular_c7_upper
#print axioms green_21_fox_kleitman_modular_c37_lower
#print axioms green_21_fox_kleitman_modular_c37_upper
#print axioms fox_kleitman_modular_three_lower_bound_eight
#print axioms fox_kleitman_modular_arity_one
#print axioms fox_kleitman_modular_arity_two
#print axioms fox_kleitman_modular_two_lower_bound_three
#print axioms not_fox_kleitman_modular_arity_two_two
#print axioms bounded_arity_modular_implies_rado
#print axioms fox_kleitman_modular_implies_green_21
#print axioms not_fox_kleitman_modular_of_not_green_21
#print axioms arity_rado_bounded_one
#print axioms arity_rado_bounded_two
#print axioms exists_failing_modular_arity_ge_three_of_not_green_21
#print axioms exists_failing_modular_arity_le_of_unbounded_arity
#print axioms palomar_unbounded_32_implies_modular_failure_between_3_and_32

end Green21FoxKleitmanModular
