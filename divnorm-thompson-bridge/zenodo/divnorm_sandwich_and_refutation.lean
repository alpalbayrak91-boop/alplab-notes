import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Order-reversing iteration, criterion for global convergence, and an example

For `F i x = b i / (σ i + ∑ j, V i j * x j ^ p)` with `b, σ > 0`, `V ≥ 0`, `p > 0`:

1. `GenSys.F2_monotone`, `GenSys.orbit_sandwiched_even`, `GenSys.orbit_sandwiched_odd`,
   `GenSys.extreme_limits_period2_and_bounds`, `GenSys.global_convergence_iff_extreme_limits_eq`:
   all positive orbits converge to one positive fixed point if and only if the two extreme
   limits of the iterates of `F ∘ F` coincide.
2. `vpos_unique_fixpt_local_stable_period2_refutation`: for `n = 2`, `p = 2`, `σ = (1, 1)`,
   `V = [[1/50, 2/5], [8, 16/25]]`, `b = (23/8, 319/25)`, the point `(5/2, 1/4)` is the only
   positive fixed point and every real eigenvalue `μ` of `A` there satisfies `2 * |μ| < 1`, but
   the box `[1/25, 1/20] x [1/15, 1/10]` is invariant under `F ∘ F`, contains a point of a
   2-cycle, and contains no orbit that converges to the fixed point.
3. For `p = 1` (not used in the paper): the potential `Φ` is not convex in `x`, and
   `u ↦ Φ (exp u)` is strictly convex.
-/

set_option linter.unusedSectionVars false

open scoped BigOperators
open Filter Topology

noncomputable section

namespace DivNormSandwichAndRefutation

lemma tendsto_sum_finset {α : Type*} [DecidableEq α] (s : Finset α)
    {g : α → ℕ → ℝ} {l : α → ℝ}
    (hg : ∀ j ∈ s, Tendsto (g j) atTop (nhds (l j))) :
    Tendsto (fun k => ∑ j ∈ s, g j k) atTop (nhds (∑ j ∈ s, l j)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih (fun j hj => hg j (Finset.mem_insert_of_mem hj)))

lemma hasDerivAt_sum_finset {α : Type*} [DecidableEq α] (s : Finset α)
    {g : α → ℝ → ℝ} {g' : α → ℝ} {x : ℝ}
    (hg : ∀ j ∈ s, HasDerivAt (g j) (g' j) x) :
    HasDerivAt (fun t => ∑ j ∈ s, g j t) (∑ j ∈ s, g' j) x := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const x (0 : ℝ)
  | @insert a s ha ih =>
    have hfun : (fun t => ∑ j ∈ insert a s, g j t) =
        fun t => g a t + ∑ j ∈ s, g j t := by
      funext t; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih (fun j hj => hg j (Finset.mem_insert_of_mem hj)))

structure GenSys (n : ℕ) [NeZero n] where
  b : Fin n → ℝ
  σ : Fin n → ℝ
  V : Fin n → Fin n → ℝ
  p : ℝ
  hb : ∀ i, 0 < b i
  hσ : ∀ i, 0 < σ i
  hV : ∀ i j, 0 ≤ V i j
  hp : 0 < p

namespace GenSys

variable {n : ℕ} [NeZero n] (sys : GenSys n)

def S (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, sys.V i j * (x j) ^ sys.p

def F (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  sys.b i / (sys.σ i + sys.S x i)

def F2 (x : Fin n → ℝ) : Fin n → ℝ :=
  sys.F (sys.F x)

lemma F2_def (x : Fin n → ℝ) : sys.F2 x = sys.F (sys.F x) := rfl

def U : Fin n → ℝ := fun i => sys.b i / sys.σ i

def L : Fin n → ℝ := sys.F sys.U

def LSeq (k : ℕ) : Fin n → ℝ := sys.F2^[k] sys.L

def USeq (k : ℕ) : Fin n → ℝ := sys.F2^[k] sys.U

def xMinus : Fin n → ℝ := fun i => ⨆ k : ℕ, sys.LSeq k i

def xPlus : Fin n → ℝ := fun i => ⨅ k : ℕ, sys.USeq k i

lemma S_nonneg {x : Fin n → ℝ} (hx : ∀ j, 0 < x j) (i : Fin n) : 0 ≤ sys.S x i := by
  unfold S
  exact Finset.sum_nonneg (fun j _ =>
    mul_nonneg (sys.hV i j) (le_of_lt (Real.rpow_pos_of_pos (hx j) sys.p)))

lemma S_mono {x y : Fin n → ℝ} (hx : ∀ j, 0 < x j) (hxy : ∀ j, x j ≤ y j) (i : Fin n) :
    sys.S x i ≤ sys.S y i := by
  unfold S
  exact Finset.sum_le_sum (fun j _ =>
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (le_of_lt (hx j)) (hxy j) (le_of_lt sys.hp))
      (sys.hV i j))

lemma F_pos {x : Fin n → ℝ} (hx : ∀ j, 0 < x j) (i : Fin n) : 0 < sys.F x i := by
  unfold F
  exact div_pos (sys.hb i) (by linarith [sys.hσ i, sys.S_nonneg hx i])

lemma F_le_U {x : Fin n → ℝ} (hx : ∀ j, 0 < x j) (i : Fin n) : sys.F x i ≤ sys.U i := by
  unfold F U
  have hden : sys.σ i ≤ sys.σ i + sys.S x i := by linarith [sys.S_nonneg hx i]
  exact div_le_div_of_nonneg_left (le_of_lt (sys.hb i)) (sys.hσ i) hden

lemma F_antitone {x y : Fin n → ℝ} (hx : ∀ j, 0 < x j) (hxy : ∀ j, x j ≤ y j) (i : Fin n) :
    sys.F y i ≤ sys.F x i := by
  unfold F
  have hden_pos : 0 < sys.σ i + sys.S x i := by linarith [sys.hσ i, sys.S_nonneg hx i]
  have hden_le : sys.σ i + sys.S x i ≤ sys.σ i + sys.S y i := by linarith [sys.S_mono hx hxy i]
  exact div_le_div_of_nonneg_left (le_of_lt (sys.hb i)) hden_pos hden_le

lemma F2_pos {x : Fin n → ℝ} (hx : ∀ j, 0 < x j) (i : Fin n) : 0 < sys.F2 x i :=
  sys.F_pos (sys.F_pos hx) i

theorem F2_monotone {x y : Fin n → ℝ} (hx : ∀ j, 0 < x j) (hxy : ∀ j, x j ≤ y j) (i : Fin n) :
    sys.F2 x i ≤ sys.F2 y i := by
  have hy : ∀ j, 0 < y j := fun j => lt_of_lt_of_le (hx j) (hxy j)
  exact sys.F_antitone (sys.F_pos hy) (sys.F_antitone hx hxy) i

lemma U_pos (i : Fin n) : 0 < sys.U i := div_pos (sys.hb i) (sys.hσ i)

lemma L_pos (i : Fin n) : 0 < sys.L i := sys.F_pos sys.U_pos i

lemma L_le_U (i : Fin n) : sys.L i ≤ sys.U i := sys.F_le_U sys.U_pos i

lemma two_step_trapping {x : Fin n → ℝ} (hx : ∀ j, 0 < x j) (i : Fin n) :
    sys.L i ≤ sys.F2 x i ∧ sys.F2 x i ≤ sys.U i :=
  ⟨sys.F_antitone (sys.F_pos hx) (sys.F_le_U hx) i, sys.F_le_U (sys.F_pos hx) i⟩

lemma F_iterate_pos {x : Fin n → ℝ} (hx : ∀ j, 0 < x j) (m : ℕ) :
    ∀ i, 0 < sys.F^[m] x i := by
  induction m with
  | zero =>
    intro i
    rw [Function.iterate_zero, id_eq]
    exact hx i
  | succ m ih =>
    intro i
    rw [Function.iterate_succ_apply']
    exact sys.F_pos ih i

lemma F2_iterate_pos {x : Fin n → ℝ} (hx : ∀ j, 0 < x j) (k : ℕ) :
    ∀ i, 0 < sys.F2^[k] x i := by
  induction k with
  | zero =>
    intro i
    rw [Function.iterate_zero, id_eq]
    exact hx i
  | succ k ih =>
    intro i
    rw [Function.iterate_succ_apply']
    exact sys.F2_pos ih i

lemma F2_iterate_eq_F_even (x : Fin n → ℝ) (k : ℕ) :
    sys.F2^[k] x = sys.F^[2 * k] x := by
  induction k with
  | zero =>
    rw [Nat.mul_zero, Function.iterate_zero, Function.iterate_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, sys.F2_def,
        Nat.mul_succ, Function.iterate_succ_apply', Function.iterate_succ_apply']

lemma F2_iterate_mono {x y : Fin n → ℝ} (hx : ∀ j, 0 < x j) (hxy : ∀ j, x j ≤ y j) (k : ℕ) :
    ∀ i, sys.F2^[k] x i ≤ sys.F2^[k] y i := by
  induction k with
  | zero =>
    intro i
    rw [Function.iterate_zero, id_eq]
    exact hxy i
  | succ k ih =>
    intro i
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact sys.F2_monotone (sys.F2_iterate_pos hx k) ih i

lemma LSeq_mono (i : Fin n) : Monotone (fun k => sys.LSeq k i) := by
  refine monotone_nat_of_le_succ (fun k => ?_)
  have h0 : ∀ j, sys.L j ≤ sys.F2 sys.L j := fun j => (sys.two_step_trapping sys.L_pos j).1
  have hk := sys.F2_iterate_mono sys.L_pos h0 k i
  have hsucc : sys.F2^[k] (sys.F2 sys.L) = sys.F2^[k + 1] sys.L :=
    (Function.iterate_succ_apply sys.F2 k sys.L).symm
  dsimp only [LSeq]
  rwa [← hsucc]

lemma USeq_anti (i : Fin n) : Antitone (fun k => sys.USeq k i) := by
  refine antitone_nat_of_succ_le (fun k => ?_)
  have h0 : ∀ j, sys.F2 sys.U j ≤ sys.U j := fun j => (sys.two_step_trapping sys.U_pos j).2
  have hk := sys.F2_iterate_mono (sys.F2_pos sys.U_pos) h0 k i
  have hsucc : sys.F2^[k] (sys.F2 sys.U) = sys.F2^[k + 1] sys.U :=
    (Function.iterate_succ_apply sys.F2 k sys.U).symm
  dsimp only [USeq]
  rwa [← hsucc]

lemma LSeq_le_USeq (k : ℕ) (i : Fin n) : sys.LSeq k i ≤ sys.USeq k i :=
  sys.F2_iterate_mono sys.L_pos sys.L_le_U k i

lemma L_le_LSeq (k : ℕ) (i : Fin n) : sys.L i ≤ sys.LSeq k i := by
  simpa [LSeq] using sys.LSeq_mono i (Nat.zero_le k)

lemma USeq_le_U (k : ℕ) (i : Fin n) : sys.USeq k i ≤ sys.U i := by
  simpa [USeq] using sys.USeq_anti i (Nat.zero_le k)

lemma LSeq_le_U (k : ℕ) (i : Fin n) : sys.LSeq k i ≤ sys.U i :=
  le_trans (sys.LSeq_le_USeq k i) (sys.USeq_le_U k i)

lemma L_le_USeq (k : ℕ) (i : Fin n) : sys.L i ≤ sys.USeq k i :=
  le_trans (sys.L_le_LSeq k i) (sys.LSeq_le_USeq k i)

theorem orbit_sandwiched_even {x0 : Fin n → ℝ} (hx0 : ∀ j, 0 < x0 j) (k : ℕ) (i : Fin n) :
    sys.LSeq k i ≤ sys.F^[2 * k + 2] x0 i ∧ sys.F^[2 * k + 2] x0 i ≤ sys.USeq k i := by
  have htrap := sys.two_step_trapping hx0
  have hlow := sys.F2_iterate_mono sys.L_pos (fun j => (htrap j).1) k i
  have hhigh := sys.F2_iterate_mono (sys.F2_pos hx0) (fun j => (htrap j).2) k i
  have hrew : sys.F2^[k] (sys.F2 x0) = sys.F^[2 * k + 2] x0 := by
    rw [sys.F2_iterate_eq_F_even (sys.F2 x0) k, sys.F2_def,
        ← Function.iterate_succ_apply, ← Function.iterate_succ_apply]
  rw [← hrew]
  exact ⟨hlow, hhigh⟩

theorem orbit_sandwiched_odd {x0 : Fin n → ℝ} (hx0 : ∀ j, 0 < x0 j) (k : ℕ) (i : Fin n) :
    sys.LSeq k i ≤ sys.F^[2 * k + 3] x0 i ∧ sys.F^[2 * k + 3] x0 i ≤ sys.USeq k i := by
  have h1 : sys.F^[2 * k + 3] x0 = sys.F^[2 * k + 2] (sys.F x0) := by
    have hadd : 2 * k + 3 = (2 * k + 2) + 1 := by omega
    rw [hadd, Function.iterate_add_apply, Function.iterate_one]
  rw [h1]
  exact sys.orbit_sandwiched_even (sys.F_pos hx0) k i

lemma F_tendsto_of_pos_seq {seq : ℕ → Fin n → ℝ} {lim : Fin n → ℝ}
    (_hseq_pos : ∀ k j, 0 < seq k j) (hlim_pos : ∀ j, 0 < lim j)
    (ht : ∀ j, Tendsto (fun k => seq k j) atTop (nhds (lim j))) (i : Fin n) :
    Tendsto (fun k => sys.F (seq k) i) atTop (nhds (sys.F lim i)) := by
  unfold F S
  have hsum : Tendsto (fun k => ∑ j : Fin n, sys.V i j * (seq k j) ^ sys.p) atTop
      (nhds (∑ j : Fin n, sys.V i j * (lim j) ^ sys.p)) :=
    tendsto_sum_finset Finset.univ (fun j _ =>
      tendsto_const_nhds.mul ((ht j).rpow_const (Or.inl (hlim_pos j).ne')))
  have hden : Tendsto (fun k => sys.σ i + ∑ j : Fin n, sys.V i j * (seq k j) ^ sys.p) atTop
      (nhds (sys.σ i + ∑ j : Fin n, sys.V i j * (lim j) ^ sys.p)) :=
    tendsto_const_nhds.add hsum
  have hden_pos : 0 < sys.σ i + sys.S lim i := by linarith [sys.hσ i, sys.S_nonneg hlim_pos i]
  exact tendsto_const_nhds.div hden (by simpa [S] using hden_pos.ne')

lemma tendsto_LSeq (i : Fin n) : Tendsto (fun k => sys.LSeq k i) atTop (nhds (sys.xMinus i)) :=
  tendsto_atTop_ciSup (sys.LSeq_mono i) ⟨sys.U i, by rintro _ ⟨k, rfl⟩; exact sys.LSeq_le_U k i⟩

lemma tendsto_USeq (i : Fin n) : Tendsto (fun k => sys.USeq k i) atTop (nhds (sys.xPlus i)) :=
  tendsto_atTop_ciInf (sys.USeq_anti i) ⟨sys.L i, by rintro _ ⟨k, rfl⟩; exact sys.L_le_USeq k i⟩

theorem extreme_limits_period2_and_bounds :
    (∀ i, sys.L i ≤ sys.xMinus i ∧ sys.xMinus i ≤ sys.xPlus i ∧ sys.xPlus i ≤ sys.U i) ∧
    sys.F sys.xMinus = sys.xPlus ∧
    sys.F sys.xPlus = sys.xMinus ∧
    (∀ y : Fin n → ℝ, (∀ i, 0 < y i) → sys.F2 y = y →
      ∀ i, sys.xMinus i ≤ y i ∧ y i ≤ sys.xPlus i) := by
  have hbounds : ∀ i, sys.L i ≤ sys.xMinus i ∧ sys.xMinus i ≤ sys.xPlus i ∧ sys.xPlus i ≤ sys.U i := by
    intro i
    have hL : sys.L i ≤ sys.xMinus i :=
      ge_of_tendsto' (sys.tendsto_LSeq i) (fun k => sys.L_le_LSeq k i)
    have hU : sys.xPlus i ≤ sys.U i :=
      le_of_tendsto' (sys.tendsto_USeq i) (fun k => sys.USeq_le_U k i)
    have hMP : sys.xMinus i ≤ sys.xPlus i :=
      le_of_tendsto_of_tendsto' (sys.tendsto_LSeq i) (sys.tendsto_USeq i)
        (fun k => sys.LSeq_le_USeq k i)
    exact ⟨hL, hMP, hU⟩
  have hxM_pos : ∀ i, 0 < sys.xMinus i := fun i => lt_of_lt_of_le (sys.L_pos i) (hbounds i).1
  have hxP_pos : ∀ i, 0 < sys.xPlus i := fun i => lt_of_lt_of_le (hxM_pos i) (hbounds i).2.1
  have hU_eq_FL : ∀ k, sys.USeq (k + 1) = sys.F (sys.LSeq k) := by
    intro k
    induction k with
    | zero =>
      dsimp [USeq, LSeq, F2, L]
    | succ k ih =>
      have h1 : sys.USeq (k + 2) = sys.F2 (sys.USeq (k + 1)) :=
        Function.iterate_succ_apply' sys.F2 (k + 1) sys.U
      have h2 : sys.LSeq (k + 1) = sys.F2 (sys.LSeq k) :=
        Function.iterate_succ_apply' sys.F2 k sys.L
      rw [h1, ih, h2]
      rfl
  have hL_eq_FU : ∀ k, sys.LSeq k = sys.F (sys.USeq k) := by
    intro k
    induction k with
    | zero =>
      dsimp [LSeq, USeq, L]
    | succ k ih =>
      have h1 : sys.LSeq (k + 1) = sys.F2 (sys.LSeq k) :=
        Function.iterate_succ_apply' sys.F2 k sys.L
      have h2 : sys.USeq (k + 1) = sys.F2 (sys.USeq k) :=
        Function.iterate_succ_apply' sys.F2 k sys.U
      rw [h1, ih, h2]
      rfl
  have hFM : sys.F sys.xMinus = sys.xPlus := by
    funext i
    have ht1 : Tendsto (fun k => sys.F (sys.LSeq k) i) atTop (nhds (sys.F sys.xMinus i)) :=
      sys.F_tendsto_of_pos_seq (fun k => sys.F2_iterate_pos sys.L_pos k) hxM_pos sys.tendsto_LSeq i
    have ht2 : Tendsto (fun k => sys.F (sys.LSeq k) i) atTop (nhds (sys.xPlus i)) := by
      have hfun : (fun k => sys.F (sys.LSeq k) i) = fun k => sys.USeq (k + 1) i := by
        funext k; rw [hU_eq_FL k]
      rw [hfun]
      exact (sys.tendsto_USeq i).comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique ht1 ht2
  have hFP : sys.F sys.xPlus = sys.xMinus := by
    funext i
    have ht1 : Tendsto (fun k => sys.F (sys.USeq k) i) atTop (nhds (sys.F sys.xPlus i)) :=
      sys.F_tendsto_of_pos_seq (fun k => sys.F2_iterate_pos sys.U_pos k) hxP_pos sys.tendsto_USeq i
    have ht2 : Tendsto (fun k => sys.F (sys.USeq k) i) atTop (nhds (sys.xMinus i)) := by
      have hfun : (fun k => sys.F (sys.USeq k) i) = fun k => sys.LSeq k i := by
        funext k; rw [hL_eq_FU k]
      rw [hfun]
      exact sys.tendsto_LSeq i
    exact tendsto_nhds_unique ht1 ht2
  refine ⟨hbounds, hFM, hFP, ?_⟩
  intro y hy hF2y i
  have hy_even : ∀ k, sys.F^[2 * k + 2] y = y := by
    intro k
    have hrew : sys.F^[2 * k + 2] y = sys.F2^[k + 1] y := by
      rw [sys.F2_iterate_eq_F_even y (k + 1)]
      have : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [this]
    rw [hrew]
    exact Function.iterate_fixed hF2y (k + 1)
  have hsand : ∀ k, sys.LSeq k i ≤ y i ∧ y i ≤ sys.USeq k i := by
    intro k
    have h := sys.orbit_sandwiched_even hy k i
    rwa [hy_even k] at h
  exact ⟨le_of_tendsto' (sys.tendsto_LSeq i) (fun k => (hsand k).1),
         ge_of_tendsto' (sys.tendsto_USeq i) (fun k => (hsand k).2)⟩

theorem global_convergence_iff_extreme_limits_eq :
    (∃ x_star : Fin n → ℝ,
      (∀ i, 0 < x_star i) ∧
      sys.F x_star = x_star ∧
      (∀ x0 : Fin n → ℝ, (∀ i, 0 < x0 i) →
        Tendsto (fun m => sys.F^[m] x0) atTop (nhds x_star))) ↔
    sys.xMinus = sys.xPlus := by
  obtain ⟨hbounds, hFM, _, _⟩ := sys.extreme_limits_period2_and_bounds
  constructor
  · rintro ⟨x_star, _, _, hconv⟩
    funext i
    have htL_full : Tendsto (fun m => sys.F^[m] sys.L i) atTop (nhds (x_star i)) :=
      (tendsto_pi_nhds.1 (hconv sys.L sys.L_pos)) i
    have htU_full : Tendsto (fun m => sys.F^[m] sys.U i) atTop (nhds (x_star i)) :=
      (tendsto_pi_nhds.1 (hconv sys.U sys.U_pos)) i
    have heven_top : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
      tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k (by decide)) tendsto_id
    have htL_sub : Tendsto (fun k => sys.LSeq k i) atTop (nhds (x_star i)) := by
      have hfun : (fun k => sys.LSeq k i) = (fun k => sys.F^[2 * k] sys.L i) := by
        funext k; rw [LSeq, sys.F2_iterate_eq_F_even]
      rw [hfun]
      exact htL_full.comp heven_top
    have htU_sub : Tendsto (fun k => sys.USeq k i) atTop (nhds (x_star i)) := by
      have hfun : (fun k => sys.USeq k i) = (fun k => sys.F^[2 * k] sys.U i) := by
        funext k; rw [USeq, sys.F2_iterate_eq_F_even]
      rw [hfun]
      exact htU_full.comp heven_top
    have h1 : sys.xMinus i = x_star i := tendsto_nhds_unique (sys.tendsto_LSeq i) htL_sub
    have h2 : sys.xPlus i = x_star i := tendsto_nhds_unique (sys.tendsto_USeq i) htU_sub
    exact h1.trans h2.symm
  · intro heq
    refine ⟨sys.xMinus, fun i => lt_of_lt_of_le (sys.L_pos i) (hbounds i).1, ?_, ?_⟩
    · rw [hFM, heq]
    · intro x0 hx0
      rw [tendsto_pi_nhds]
      intro i
      have htL : Tendsto (fun k => sys.LSeq k i) atTop (nhds (sys.xMinus i)) := sys.tendsto_LSeq i
      have htU : Tendsto (fun k => sys.USeq k i) atTop (nhds (sys.xMinus i)) := by
        rw [heq]; exact sys.tendsto_USeq i
      rw [Metric.tendsto_atTop] at htL htU ⊢
      intro ε hε
      obtain ⟨N1, hN1⟩ := htL ε hε
      obtain ⟨N2, hN2⟩ := htU ε hε
      refine ⟨2 * max N1 N2 + 2, fun m hm => ?_⟩
      set k := (m - 2) / 2
      have hk1 : N1 ≤ k := by dsimp [k]; omega
      have hk2 : N2 ≤ k := by dsimp [k]; omega
      have hL_dist : |sys.LSeq k i - sys.xMinus i| < ε := by
        simpa [Real.dist_eq] using hN1 k hk1
      have hU_dist : |sys.USeq k i - sys.xMinus i| < ε := by
        simpa [Real.dist_eq] using hN2 k hk2
      have hm_cases : m = 2 * k + 2 ∨ m = 2 * k + 3 := by dsimp [k]; omega
      have hsand : sys.LSeq k i ≤ sys.F^[m] x0 i ∧ sys.F^[m] x0 i ≤ sys.USeq k i := by
        rcases hm_cases with hm_eq | hm_eq
        · rw [hm_eq]; exact sys.orbit_sandwiched_even hx0 k i
        · rw [hm_eq]; exact sys.orbit_sandwiched_odd hx0 k i
      rw [Real.dist_eq, abs_lt]
      rw [abs_lt] at hL_dist hU_dist
      exact ⟨by linarith, by linarith⟩

end GenSys

def vposSys : GenSys 2 where
  b := ![23 / 8, 319 / 25]
  σ := ![1, 1]
  V := ![![1 / 50, 2 / 5], ![8, 16 / 25]]
  p := 2
  hb := by intro i; fin_cases i <;> norm_num
  hσ := by intro i; fin_cases i <;> norm_num
  hV := by intro i j; fin_cases i <;> fin_cases j <;> norm_num
  hp := by norm_num

def vposAstar (x : Fin 2 → ℝ) (i j : Fin 2) : ℝ :=
  vposSys.V i j * (x j) ^ vposSys.p / (vposSys.σ i + vposSys.S x i)

lemma vpos_S_eq (x : Fin 2 → ℝ) :
    vposSys.S x 0 = (1 / 50) * (x 0) ^ 2 + (2 / 5) * (x 1) ^ 2 ∧
    vposSys.S x 1 = 8 * (x 0) ^ 2 + (16 / 25) * (x 1) ^ 2 := by
  have hp2 : ∀ t : ℝ, t ^ (2 : ℝ) = t ^ 2 := fun t => by exact_mod_cast Real.rpow_natCast t 2
  constructor
  · unfold GenSys.S
    simp [Fin.sum_univ_two, vposSys, hp2]
  · unfold GenSys.S
    simp [Fin.sum_univ_two, vposSys, hp2]

lemma vpos_eliminant_factor (x : ℝ) :
    (575 - 200 * x - 4 * x ^ 3) * (9200 - 1200 * x + 15936 * x ^ 3) ^ 2 -
      (319 : ℝ) ^ 2 * 512000 * x ^ 3 =
    -256 * (2 * x - 5) *
      (900000 * (x - 5) ^ 2 + x ^ 3 * (1600 * x - 9000) ^ 2 + x ^ 4 * (4000 * x - 1000) ^ 2 +
        15521875 + 1065000 * x + 22875 * x ^ 2 + 9896250 * x ^ 3 +
        1230500 * x ^ 4 + 783700 * x ^ 5 + 95303000 * x ^ 6 +
        4960080 * x ^ 7 + 1984032 * x ^ 8) := by
  ring

theorem vpos_unique_fixpt_local_stable_period2_refutation :
    let xs : Fin 2 → ℝ := ![5 / 2, 1 / 4]
    let uBox : Fin 2 → ℝ := ![1 / 25, 1 / 15]
    let vBox : Fin 2 → ℝ := ![1 / 20, 1 / 10]
    let Bminus : Set (Fin 2 → ℝ) := {x | ∀ i, uBox i ≤ x i ∧ x i ≤ vBox i}
    (∀ i j, 0 < vposSys.V i j) ∧
    vposSys.F xs = xs ∧
    (∀ y : Fin 2 → ℝ, (∀ i, 0 < y i) → vposSys.F y = y → y = xs) ∧
    (vposAstar xs 0 0 = 5 / 46 ∧ vposAstar xs 0 1 = 1 / 46 ∧
     vposAstar xs 1 0 = 625 / 638 ∧ vposAstar xs 1 1 = 1 / 1276) ∧
    (∀ (v : Fin 2 → ℝ) (μ : ℝ), (∃ i, v i ≠ 0) →
      (∀ i, ∑ j : Fin 2, vposAstar xs i j * v j = μ * v i) →
      (2 : ℝ) * |μ| < 1) ∧
    (∀ i, uBox i < vposSys.F2 uBox i ∧ vposSys.F2 vBox i < vBox i) ∧
    (∀ x0 ∈ Bminus, (∀ k, vposSys.F2^[k] x0 ∈ Bminus) ∧
      ¬ Tendsto (fun m => vposSys.F^[m] x0) atTop (nhds xs)) ∧
    (∃ pMinus ∈ Bminus,
      (∀ i, 0 < pMinus i) ∧
      pMinus ≠ vposSys.F pMinus ∧
      vposSys.F (vposSys.F pMinus) = pMinus) := by
  intro xs uBox vBox Bminus
  have hV_pos : ∀ i j, 0 < vposSys.V i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [vposSys]
  have hS_xs : vposSys.S xs 0 = 3 / 20 ∧ vposSys.S xs 1 = 1251 / 25 := by
    obtain ⟨h0, h1⟩ := vpos_S_eq xs
    exact ⟨by rw [h0]; simp [xs]; norm_num, by rw [h1]; simp [xs]; norm_num⟩
  have hfix_xs : vposSys.F xs = xs := by
    funext i; fin_cases i
    · dsimp; unfold GenSys.F; rw [hS_xs.1]; simp [vposSys, xs]; norm_num
    · dsimp; unfold GenSys.F; rw [hS_xs.2]; simp [vposSys, xs]; norm_num
  have huniq : ∀ y : Fin 2 → ℝ, (∀ i, 0 < y i) → vposSys.F y = y → y = xs := by
    intro y hy hfy
    have hy0 : 0 < y 0 := hy 0
    have hy1 : 0 < y 1 := hy 1
    obtain ⟨hSy0, hSy1⟩ := vpos_S_eq y
    have hd0 : 0 < vposSys.σ 0 + vposSys.S y 0 := by linarith [vposSys.hσ 0, vposSys.S_nonneg hy 0]
    have hd1 : 0 < vposSys.σ 1 + vposSys.S y 1 := by linarith [vposSys.hσ 1, vposSys.S_nonneg hy 1]
    have hf0 : vposSys.b 0 = y 0 * (vposSys.σ 0 + vposSys.S y 0) := by
      have h := congrFun hfy 0
      unfold GenSys.F at h
      exact (div_eq_iff hd0.ne').1 h
    have hf1 : vposSys.b 1 = y 1 * (vposSys.σ 1 + vposSys.S y 1) := by
      have h := congrFun hfy 1
      unfold GenSys.F at h
      exact (div_eq_iff hd1.ne').1 h
    rw [hSy0] at hf0
    rw [hSy1] at hf1
    dsimp [vposSys] at hf0 hf1
    have heq1 : 80 * y 0 * (y 1) ^ 2 = 575 - 200 * y 0 - 4 * (y 0) ^ 3 := by linarith
    have heq2 : y 1 * (9200 - 1200 * y 0 + 15936 * (y 0) ^ 3) = 319 * 80 * y 0 := by
      have hmul : 2000 * y 0 * (319 / 25) =
          2000 * y 0 * (y 1 * (1 + (8 * (y 0) ^ 2 + 16 / 25 * (y 1) ^ 2))) :=
        congrArg (fun z => 2000 * y 0 * z) hf1
      have hrhs : 2000 * y 0 * (y 1 * (1 + (8 * (y 0) ^ 2 + 16 / 25 * (y 1) ^ 2))) =
          y 1 * (2000 * y 0 + 16000 * (y 0) ^ 3 + 16 * (80 * y 0 * (y 1) ^ 2)) := by ring
      rw [hrhs, heq1] at hmul
      linarith
    have helim : (575 - 200 * y 0 - 4 * (y 0) ^ 3) * (9200 - 1200 * y 0 + 15936 * (y 0) ^ 3) ^ 2 -
        (319 : ℝ) ^ 2 * 512000 * (y 0) ^ 3 = 0 := by
      have hsq : (80 * y 0 * (y 1) ^ 2) * (9200 - 1200 * y 0 + 15936 * (y 0) ^ 3) ^ 2 =
          80 * y 0 * (y 1 * (9200 - 1200 * y 0 + 15936 * (y 0) ^ 3)) ^ 2 := by ring
      rw [← heq1, hsq, heq2]
      ring
    rw [vpos_eliminant_factor (y 0)] at helim
    have hQ_pos : 0 < 900000 * (y 0 - 5) ^ 2 + (y 0) ^ 3 * (1600 * y 0 - 9000) ^ 2 +
        (y 0) ^ 4 * (4000 * y 0 - 1000) ^ 2 + 15521875 + 1065000 * y 0 + 22875 * (y 0) ^ 2 +
        9896250 * (y 0) ^ 3 + 1230500 * (y 0) ^ 4 + 783700 * (y 0) ^ 5 +
        95303000 * (y 0) ^ 6 + 4960080 * (y 0) ^ 7 + 1984032 * (y 0) ^ 8 := by
      positivity
    have hy0_eq : y 0 = 5 / 2 := by nlinarith
    have hy1_sq : (y 1 - 1 / 4) * (y 1 + 1 / 4) = 0 := by
      rw [hy0_eq] at heq1
      nlinarith
    have hy1_eq : y 1 = 1 / 4 := by
      have h := (mul_eq_zero.1 hy1_sq).resolve_right (by linarith)
      linarith
    funext i; fin_cases i
    · simpa [xs] using hy0_eq
    · simpa [xs] using hy1_eq
  have hA : vposAstar xs 0 0 = 5 / 46 ∧ vposAstar xs 0 1 = 1 / 46 ∧
      vposAstar xs 1 0 = 625 / 638 ∧ vposAstar xs 1 1 = 1 / 1276 := by
    have hp2 : ∀ t : ℝ, t ^ vposSys.p = t ^ 2 := fun t => by
      dsimp [vposSys]; exact_mod_cast Real.rpow_natCast t 2
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold vposAstar; rw [hp2, hS_xs.1]; simp [vposSys, xs]; norm_num
    · unfold vposAstar; rw [hp2, hS_xs.1]; simp [vposSys, xs]; norm_num
    · unfold vposAstar; rw [hp2, hS_xs.2]; simp [vposSys, xs]; norm_num
    · unfold vposAstar; rw [hp2, hS_xs.2]; simp [vposSys, xs]; norm_num
  have heig : ∀ (v : Fin 2 → ℝ) (μ : ℝ), (∃ i, v i ≠ 0) →
      (∀ i, ∑ j : Fin 2, vposAstar xs i j * v j = μ * v i) →
      (2 : ℝ) * |μ| < 1 := by
    intro v μ ⟨i0, hi0⟩ hAv
    have h0 := hAv 0
    have h1 := hAv 1
    simp [Fin.sum_univ_two, hA.1, hA.2.1, hA.2.2.1, hA.2.2.2] at h0 h1
    have hchar0 : (μ ^ 2 - (3213 / 29348) * μ - 1245 / 58696) * v 0 = 0 := by
      have hid0 : (μ ^ 2 - (3213 / 29348) * μ - 1245 / 58696) * v 0 =
          (μ - 1 / 1276) * (μ * v 0 - (5 / 46 * v 0 + 46⁻¹ * v 1)) +
          (1 / 46) * (μ * v 1 - (625 / 638 * v 0 + 1276⁻¹ * v 1)) := by ring
      rw [hid0, h0, h1]
      ring
    have hchar1 : (μ ^ 2 - (3213 / 29348) * μ - 1245 / 58696) * v 1 = 0 := by
      have hid1 : (μ ^ 2 - (3213 / 29348) * μ - 1245 / 58696) * v 1 =
          (μ - 5 / 46) * (μ * v 1 - (625 / 638 * v 0 + 1276⁻¹ * v 1)) +
          (625 / 638) * (μ * v 0 - (5 / 46 * v 0 + 46⁻¹ * v 1)) := by ring
      rw [hid1, h0, h1]
      ring
    have hchar : μ ^ 2 - (3213 / 29348) * μ - 1245 / 58696 = 0 := by
      fin_cases i0
      · exact (mul_eq_zero.1 hchar0).resolve_right hi0
      · exact (mul_eq_zero.1 hchar1).resolve_right hi0
    have hlt_half : μ < 1 / 2 := by
      by_contra hge
      have hge' : 1 / 2 ≤ μ := not_lt.mp hge
      nlinarith [sq_nonneg (μ - 1 / 2)]
    have hgt_nhalf : -(1 / 2 : ℝ) < μ := by
      by_contra hle
      have hle' : μ ≤ -(1 / 2 : ℝ) := not_lt.mp hle
      nlinarith [sq_nonneg (μ + 1 / 2)]
    have habs : |μ| < 1 / 2 := abs_lt.2 ⟨hgt_nhalf, hlt_half⟩
    linarith
  have hu_pos : ∀ i, 0 < uBox i := by intro i; fin_cases i <;> norm_num [uBox]
  have huv_le : ∀ i, uBox i ≤ vBox i := by intro i; fin_cases i <;> norm_num [uBox, vBox]
  have hcorners : ∀ i, uBox i < vposSys.F2 uBox i ∧ vposSys.F2 vBox i < vBox i := by
    have hSu : vposSys.S uBox 0 = 509 / 281250 ∧ vposSys.S uBox 1 = 88 / 5625 := by
      obtain ⟨h0, h1⟩ := vpos_S_eq uBox
      exact ⟨by rw [h0]; simp [uBox]; norm_num, by rw [h1]; simp [uBox]; norm_num⟩
    have hFu : vposSys.F uBox 0 = 3234375 / 1127036 ∧ vposSys.F uBox 1 = 2475 / 197 := by
      constructor
      · unfold GenSys.F; rw [hSu.1]; simp [vposSys]; norm_num
      · unfold GenSys.F; rw [hSu.2]; simp [vposSys]; norm_num
    have hSFu : vposSys.S (vposSys.F uBox) 0 =
        (1 / 50) * (3234375 / 1127036 : ℝ) ^ 2 + (2 / 5) * (2475 / 197 : ℝ) ^ 2 ∧
        vposSys.S (vposSys.F uBox) 1 =
        8 * (3234375 / 1127036 : ℝ) ^ 2 + (16 / 25) * (2475 / 197 : ℝ) ^ 2 := by
      obtain ⟨h0, h1⟩ := vpos_S_eq (vposSys.F uBox)
      rw [hFu.1, hFu.2] at h0 h1
      exact ⟨h0, h1⟩
    have hSv : vposSys.S vBox 0 = 81 / 20000 ∧ vposSys.S vBox 1 = 33 / 1250 := by
      obtain ⟨h0, h1⟩ := vpos_S_eq vBox
      exact ⟨by rw [h0]; simp [vBox]; norm_num, by rw [h1]; simp [vBox]; norm_num⟩
    have hFv : vposSys.F vBox 0 = 57500 / 20081 ∧ vposSys.F vBox 1 = 15950 / 1283 := by
      constructor
      · unfold GenSys.F; rw [hSv.1]; simp [vposSys]; norm_num
      · unfold GenSys.F; rw [hSv.2]; simp [vposSys]; norm_num
    have hSFv : vposSys.S (vposSys.F vBox) 0 =
        (1 / 50) * (57500 / 20081 : ℝ) ^ 2 + (2 / 5) * (15950 / 1283 : ℝ) ^ 2 ∧
        vposSys.S (vposSys.F vBox) 1 =
        8 * (57500 / 20081 : ℝ) ^ 2 + (16 / 25) * (15950 / 1283 : ℝ) ^ 2 := by
      obtain ⟨h0, h1⟩ := vpos_S_eq (vposSys.F vBox)
      rw [hFv.1, hFv.2] at h0 h1
      exact ⟨h0, h1⟩
    intro i; fin_cases i
    · constructor
      · change uBox 0 < vposSys.b 0 / (vposSys.σ 0 + vposSys.S (vposSys.F uBox) 0)
        rw [hSFu.1]; simp [vposSys, uBox]; norm_num
      · change vposSys.b 0 / (vposSys.σ 0 + vposSys.S (vposSys.F vBox) 0) < vBox 0
        rw [hSFv.1]; simp [vposSys, vBox]; norm_num
    · constructor
      · change uBox 1 < vposSys.b 1 / (vposSys.σ 1 + vposSys.S (vposSys.F uBox) 1)
        rw [hSFu.2]; simp [vposSys, uBox]; norm_num
      · change vposSys.b 1 / (vposSys.σ 1 + vposSys.S (vposSys.F vBox) 1) < vBox 1
        rw [hSFv.2]; simp [vposSys, vBox]; norm_num
  have hB_maps : ∀ x ∈ Bminus, vposSys.F2 x ∈ Bminus := by
    intro x hx i
    have hx_pos : ∀ j, 0 < x j := fun j => lt_of_lt_of_le (hu_pos j) (hx j).1
    have hlow : vposSys.F2 uBox i ≤ vposSys.F2 x i :=
      vposSys.F2_monotone hu_pos (fun j => (hx j).1) i
    have hhigh : vposSys.F2 x i ≤ vposSys.F2 vBox i :=
      vposSys.F2_monotone hx_pos (fun j => (hx j).2) i
    exact ⟨le_trans (le_of_lt (hcorners i).1) hlow, le_trans hhigh (le_of_lt (hcorners i).2)⟩
  have hB_iter : ∀ x0 ∈ Bminus, ∀ k, vposSys.F2^[k] x0 ∈ Bminus := by
    intro x0 hx0 k
    induction k with
    | zero => exact hx0
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hB_maps _ ih
  have htrap : ∀ x0 ∈ Bminus, (∀ k, vposSys.F2^[k] x0 ∈ Bminus) ∧
      ¬ Tendsto (fun m => vposSys.F^[m] x0) atTop (nhds xs) := by
    intro x0 hx0
    refine ⟨hB_iter x0 hx0, fun ht => ?_⟩
    have ht0 : Tendsto (fun m => vposSys.F^[m] x0 0) atTop (nhds (xs 0)) :=
      (tendsto_pi_nhds.1 ht) 0
    have heven_top : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
      tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k (by decide)) tendsto_id
    have hsub : Tendsto (fun k => vposSys.F2^[k] x0 0) atTop (nhds (xs 0)) := by
      have hfun : (fun k => vposSys.F2^[k] x0 0) = (fun k => vposSys.F^[2 * k] x0 0) := by
        funext k; rw [vposSys.F2_iterate_eq_F_even]
      rw [hfun]
      exact ht0.comp heven_top
    have hle : xs 0 ≤ vBox 0 :=
      le_of_tendsto' hsub (fun k => (hB_iter x0 hx0 k 0).2)
    simp [xs, vBox] at hle
    norm_num at hle
  have hperiod2 : ∃ pMinus ∈ Bminus,
      (∀ i, 0 < pMinus i) ∧ pMinus ≠ vposSys.F pMinus ∧ vposSys.F (vposSys.F pMinus) = pMinus := by
    have hu_in : uBox ∈ Bminus := fun i => ⟨le_rfl, huv_le i⟩
    let seq : ℕ → Fin 2 → ℝ := fun k => vposSys.F2^[k] uBox
    have hseq_mono : ∀ i, Monotone (fun k => seq k i) := by
      intro i
      refine monotone_nat_of_le_succ (fun k => ?_)
      have h0 : ∀ j, uBox j ≤ vposSys.F2 uBox j := fun j => le_of_lt (hcorners j).1
      have hk := vposSys.F2_iterate_mono hu_pos h0 k i
      have hsucc : vposSys.F2^[k] (vposSys.F2 uBox) = vposSys.F2^[k + 1] uBox :=
        (Function.iterate_succ_apply vposSys.F2 k uBox).symm
      dsimp only [seq]
      rwa [← hsucc]
    let pMinus : Fin 2 → ℝ := fun i => ⨆ k : ℕ, seq k i
    have hseq_tendsto : ∀ i, Tendsto (fun k => seq k i) atTop (nhds (pMinus i)) := fun i =>
      tendsto_atTop_ciSup (hseq_mono i) ⟨vBox i, by rintro _ ⟨k, rfl⟩; exact (hB_iter uBox hu_in k i).2⟩
    have hp_in : pMinus ∈ Bminus := by
      intro i
      exact ⟨ge_of_tendsto' (hseq_tendsto i) (fun k => (hB_iter uBox hu_in k i).1),
             le_of_tendsto' (hseq_tendsto i) (fun k => (hB_iter uBox hu_in k i).2)⟩
    have hp_pos : ∀ i, 0 < pMinus i := fun i => lt_of_lt_of_le (hu_pos i) (hp_in i).1
    have hseq_pos : ∀ k i, 0 < seq k i := fun k i => lt_of_lt_of_le (hu_pos i) (hB_iter uBox hu_in k i).1
    have hFp_pos : ∀ i, 0 < vposSys.F pMinus i := vposSys.F_pos hp_pos
    have hF_seq : ∀ i, Tendsto (fun k => vposSys.F (seq k) i) atTop (nhds (vposSys.F pMinus i)) :=
      fun i => vposSys.F_tendsto_of_pos_seq hseq_pos hp_pos hseq_tendsto i
    have hF2_seq : ∀ i, Tendsto (fun k => vposSys.F (vposSys.F (seq k)) i) atTop
        (nhds (vposSys.F (vposSys.F pMinus) i)) :=
      fun i => vposSys.F_tendsto_of_pos_seq (fun k => vposSys.F_pos (hseq_pos k)) hFp_pos hF_seq i
    have hF2p : vposSys.F (vposSys.F pMinus) = pMinus := by
      funext i
      have hshift : Tendsto (fun k => vposSys.F (vposSys.F (seq k)) i) atTop (nhds (pMinus i)) := by
        have hfun : (fun k => vposSys.F (vposSys.F (seq k)) i) = fun k => seq (k + 1) i := by
          funext k
          have hs : seq (k + 1) = vposSys.F2 (seq k) := Function.iterate_succ_apply' vposSys.F2 k uBox
          rw [hs]
          rfl
        rw [hfun]
        exact (hseq_tendsto i).comp (tendsto_add_atTop_nat 1)
      exact tendsto_nhds_unique (hF2_seq i) hshift
    have hp_ne : pMinus ≠ vposSys.F pMinus := by
      intro heq
      have hxs_eq : pMinus = xs := huniq pMinus hp_pos heq.symm
      have hle : pMinus 0 ≤ vBox 0 := (hp_in 0).2
      rw [hxs_eq] at hle
      simp [xs, vBox] at hle
      norm_num at hle
    exact ⟨pMinus, hp_in, hp_pos, hp_ne, hF2p⟩
  exact ⟨hV_pos, hfix_xs, huniq, hA, heig, hcorners, htrap, hperiod2⟩

lemma one_add_lt_exp_of_ne_zero {u : ℝ} (hu : u ≠ 0) : 1 + u < Real.exp u := by
  by_cases hle : u ≤ -1
  · linarith [Real.exp_pos u]
  · have hgt : -1 < u := not_le.mp hle
    have hpos : 0 < 1 + u / 2 := by linarith
    have hhalf : 1 + u / 2 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
    have hsq : (1 + u / 2) ^ 2 ≤ (Real.exp (u / 2)) ^ 2 := by nlinarith
    have hexp_sq : (Real.exp (u / 2)) ^ 2 = Real.exp u := by
      rw [sq, ← Real.exp_add]
      ring_nf
    have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero hu
    nlinarith

lemma exp_strict_convex_comb {s t a c : ℝ} (hst : s ≠ t) (ha : 0 < a) (hc : 0 < c) (hac : a + c = 1) :
    Real.exp (a * s + c * t) < a * Real.exp s + c * Real.exp t := by
  set m := a * s + c * t
  have ha_eq : a = 1 - c := by linarith
  have hc_eq : c = 1 - a := by linarith
  have hsm : s - m ≠ 0 := by
    have : s - m = c * (s - t) := by dsimp [m]; rw [ha_eq]; ring
    rw [this]
    exact mul_ne_zero hc.ne' (sub_ne_zero.2 hst)
  have htm : t - m ≠ 0 := by
    have : t - m = -a * (s - t) := by dsimp [m]; rw [hc_eq]; ring
    rw [this]
    exact mul_ne_zero (neg_ne_zero.2 ha.ne') (sub_ne_zero.2 hst)
  have h1 : 1 + (s - m) < Real.exp (s - m) := one_add_lt_exp_of_ne_zero hsm
  have h2 : 1 + (t - m) < Real.exp (t - m) := one_add_lt_exp_of_ne_zero htm
  have hcomb : 1 < a * Real.exp (s - m) + c * Real.exp (t - m) := by
    have hlin : a * (1 + (s - m)) + c * (1 + (t - m)) = 1 := by
      dsimp [m]; rw [ha_eq]; ring
    nlinarith
  have hm_pos : 0 < Real.exp m := Real.exp_pos m
  have hmul : Real.exp m * 1 < Real.exp m * (a * Real.exp (s - m) + c * Real.exp (t - m)) :=
    mul_lt_mul_of_pos_left hcomb hm_pos
  have hrhs : Real.exp m * (a * Real.exp (s - m) + c * Real.exp (t - m)) =
      a * Real.exp s + c * Real.exp t := by
    have es : Real.exp m * Real.exp (s - m) = Real.exp s := by
      rw [← Real.exp_add]; congr 1; ring
    have et : Real.exp m * Real.exp (t - m) = Real.exp t := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp m * (a * Real.exp (s - m) + c * Real.exp (t - m))
        = a * (Real.exp m * Real.exp (s - m)) + c * (Real.exp m * Real.exp (t - m)) := by ring
      _ = a * Real.exp s + c * Real.exp t := by rw [es, et]
  linarith

lemma exp_convex_comb_le {s t a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a + c = 1) :
    Real.exp (a * s + c * t) ≤ a * Real.exp s + c * Real.exp t := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hc1 : c = 1 := by linarith
    subst hc1; simp
  · rcases eq_or_lt_of_le hc with rfl | hc_pos
    · have ha1 : a = 1 := by linarith
      subst ha1; simp
    · by_cases hst : s = t
      · subst hst
        have hlin : a * s + c * s = s := by
          have ha_eq : a = 1 - c := by linarith
          rw [ha_eq]; ring
        rw [hlin]
        have hrhs : a * Real.exp s + c * Real.exp s = Real.exp s := by
          have ha_eq : a = 1 - c := by linarith
          rw [ha_eq]; ring
        rw [hrhs]
      · exact le_of_lt (exp_strict_convex_comb hst ha_pos hc_pos hac)

def EuclideanPhi {n : ℕ} (b σ : Fin n → ℝ) (V : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, V i j * x i * x j) +
    (∑ i : Fin n, σ i * x i) - (∑ i : Fin n, b i * Real.log (x i))

def LogConePsi {n : ℕ} (b σ : Fin n → ℝ) (V : Fin n → Fin n → ℝ) (u : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, V i j * Real.exp (u i + u j)) +
    (∑ i : Fin n, σ i * Real.exp (u i)) - (∑ i : Fin n, b i * u i)

theorem euclidean_phi_not_convex_witness :
    let b : Fin 2 → ℝ := ![1, 1]
    let σ : Fin 2 → ℝ := ![1, 1]
    let V : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![1, 0]]
    let xA : Fin 2 → ℝ := ![1, 3]
    let xB : Fin 2 → ℝ := ![3, 1]
    let xM : Fin 2 → ℝ := ![2, 2]
    (∀ i j, V i j = V j i ∧ 0 ≤ V i j) ∧
    (∀ i, 0 < xA i ∧ 0 < xB i ∧ xM i = (1 / 2 : ℝ) * xA i + (1 / 2 : ℝ) * xB i) ∧
    (1 / 2 : ℝ) * EuclideanPhi b σ V xA + (1 / 2 : ℝ) * EuclideanPhi b σ V xB <
      EuclideanPhi b σ V xM := by
  intro b σ V xA xB xM
  refine ⟨?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [V]
  · intro i; fin_cases i <;> norm_num [xA, xB, xM]
  · have hPhiA : EuclideanPhi b σ V xA = 7 - Real.log 3 := by
      unfold EuclideanPhi
      simp [Fin.sum_univ_two, b, σ, V, xA]
      ring
    have hPhiB : EuclideanPhi b σ V xB = 7 - Real.log 3 := by
      unfold EuclideanPhi
      simp [Fin.sum_univ_two, b, σ, V, xB]
      ring
    have hPhiM : EuclideanPhi b σ V xM = 8 - 2 * Real.log 2 := by
      unfold EuclideanPhi
      simp [Fin.sum_univ_two, b, σ, V, xM]
      ring
    rw [hPhiA, hPhiB, hPhiM]
    have hlog4 : 2 * Real.log 2 = Real.log 4 := by
      have h4 : (4 : ℝ) = 2 * 2 := by norm_num
      rw [h4, Real.log_mul (by norm_num) (by norm_num)]
      ring
    have hdiff : Real.log 4 - Real.log 3 = Real.log (4 / 3) :=
      (Real.log_div (by norm_num) (by norm_num)).symm
    have h43_lt_exp1 : (4 / 3 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have hlog_lt_one : Real.log (4 / 3) < 1 := by
      calc Real.log (4 / 3) < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h43_lt_exp1
        _ = 1 := Real.log_exp 1
    linarith

theorem log_cone_psi_strict_convex {n : ℕ}
    (b σ : Fin n → ℝ) (V : Fin n → Fin n → ℝ)
    (hσ : ∀ i, 0 < σ i) (hV : ∀ i j, 0 ≤ V i j)
    {u v : Fin n → ℝ} (huv : u ≠ v) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (hac : a + c = 1) :
    LogConePsi b σ V (fun i => a * u i + c * v i) <
      a * LogConePsi b σ V u + c * LogConePsi b σ V v := by
  obtain ⟨i0, hi0⟩ := Function.ne_iff.mp huv
  have hV_term :
      ∑ i : Fin n, ∑ j : Fin n, V i j * Real.exp ((a * u i + c * v i) + (a * u j + c * v j)) ≤
      a * (∑ i : Fin n, ∑ j : Fin n, V i j * Real.exp (u i + u j)) +
        c * (∑ i : Fin n, ∑ j : Fin n, V i j * Real.exp (v i + v j)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    have harg : (a * u i + c * v i) + (a * u j + c * v j) =
        a * (u i + u j) + c * (v i + v j) := by ring
    rw [harg]
    have hexp := exp_convex_comb_le (le_of_lt ha) (le_of_lt hc) hac (s := u i + u j) (t := v i + v j)
    have hmul := mul_le_mul_of_nonneg_left hexp (hV i j)
    linarith
  have hσ_term :
      ∑ i : Fin n, σ i * Real.exp (a * u i + c * v i) <
      a * (∑ i : Fin n, σ i * Real.exp (u i)) + c * (∑ i : Fin n, σ i * Real.exp (v i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [← Finset.add_sum_erase Finset.univ (fun i => σ i * Real.exp (a * u i + c * v i)) (Finset.mem_univ i0)]
    rw [← Finset.add_sum_erase Finset.univ (fun i => a * (σ i * Real.exp (u i)) + c * (σ i * Real.exp (v i))) (Finset.mem_univ i0)]
    apply add_lt_add_of_lt_of_le
    · have hexp := exp_strict_convex_comb hi0 ha hc hac
      have hmul := mul_lt_mul_of_pos_left hexp (hσ i0)
      linarith
    · apply Finset.sum_le_sum
      intro i _
      have hexp := exp_convex_comb_le (le_of_lt ha) (le_of_lt hc) hac (s := u i) (t := v i)
      have hmul := mul_le_mul_of_nonneg_left hexp (le_of_lt (hσ i))
      linarith
  have hb_term :
      ∑ i : Fin n, b i * (a * u i + c * v i) =
      a * (∑ i : Fin n, b i * u i) + c * (∑ i : Fin n, b i * v i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold LogConePsi
  linarith

theorem log_cone_psi_stationary_iff_fixed_point {n : ℕ}
    (b σ : Fin n → ℝ) (V : Fin n → Fin n → ℝ)
    (hσ : ∀ i, 0 < σ i) (hV : ∀ i j, 0 ≤ V i j) (hsym : ∀ i j, V i j = V j i)
    (u : Fin n → ℝ) :
    (∀ k : Fin n, HasDerivAt (fun t : ℝ => LogConePsi b σ V (Function.update u k t)) 0 (u k)) ↔
    (∀ k : Fin n,
      b k / (σ k + ∑ j : Fin n, V k j * Real.exp (u j)) = Real.exp (u k)) := by
  have hderiv_each : ∀ k : Fin n,
      HasDerivAt (fun t : ℝ => LogConePsi b σ V (Function.update u k t))
        (Real.exp (u k) * (σ k + ∑ j : Fin n, V k j * Real.exp (u j)) - b k) (u k) := by
    intro k
    have hV_deriv : HasDerivAt
        (fun t : ℝ => ∑ i : Fin n, ∑ j : Fin n,
          V i j * Real.exp (Function.update u k t i + Function.update u k t j))
        (2 * Real.exp (u k) * ∑ j : Fin n, V k j * Real.exp (u j)) (u k) := by
      have hcell : ∀ i j : Fin n,
          HasDerivAt (fun t : ℝ => V i j * Real.exp (Function.update u k t i + Function.update u k t j))
            (V i j * Real.exp (u i + u j) * ((if i = k then 1 else 0) + (if j = k then 1 else 0))) (u k) := by
        intro i j
        have hi : HasDerivAt (fun t : ℝ => Function.update u k t i) (if i = k then 1 else 0) (u k) := by
          by_cases hik : i = k
          · subst hik
            simp only [Function.update_self, ↓reduceIte]
            exact hasDerivAt_id (u i)
          · simp only [Function.update_of_ne hik, hik, ↓reduceIte]
            exact hasDerivAt_const (u k) (u i)
        have hj : HasDerivAt (fun t : ℝ => Function.update u k t j) (if j = k then 1 else 0) (u k) := by
          by_cases hjk : j = k
          · subst hjk
            simp only [Function.update_self, ↓reduceIte]
            exact hasDerivAt_id (u j)
          · simp only [Function.update_of_ne hjk, hjk, ↓reduceIte]
            exact hasDerivAt_const (u k) (u j)
        have hsum_ij : HasDerivAt (fun t => Function.update u k t i + Function.update u k t j)
            ((if i = k then 1 else 0) + (if j = k then 1 else 0)) (u k) := hi.add hj
        have hexp : HasDerivAt (fun t => Real.exp (Function.update u k t i + Function.update u k t j))
            (Real.exp (u i + u j) * ((if i = k then 1 else 0) + (if j = k then 1 else 0))) (u k) := by
          simpa only [Function.comp_def, Function.update_eq_self] using
            (Real.hasDerivAt_exp (Function.update u k (u k) i + Function.update u k (u k) j)).comp (u k) hsum_ij
        simpa only [mul_assoc] using hexp.const_mul (V i j)
      have hsum := hasDerivAt_sum_finset Finset.univ
        (fun i _ => hasDerivAt_sum_finset Finset.univ (fun j _ => hcell i j))
      have heq_val : (∑ i : Fin n, ∑ j : Fin n,
          V i j * Real.exp (u i + u j) * ((if i = k then (1 : ℝ) else 0) + (if j = k then 1 else 0))) =
          2 * Real.exp (u k) * ∑ j : Fin n, V k j * Real.exp (u j) := by
        have hsplit : (∑ i : Fin n, ∑ j : Fin n,
            V i j * Real.exp (u i + u j) * ((if i = k then (1 : ℝ) else 0) + (if j = k then 1 else 0))) =
            (∑ i : Fin n, ∑ j : Fin n, V i j * Real.exp (u i + u j) * (if i = k then 1 else 0)) +
            (∑ i : Fin n, ∑ j : Fin n, V i j * Real.exp (u i + u j) * (if j = k then 1 else 0)) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro j _
          ring
        rw [hsplit]
        have hs1 : (∑ i : Fin n, ∑ j : Fin n, V i j * Real.exp (u i + u j) * (if i = k then (1 : ℝ) else 0)) =
            Real.exp (u k) * ∑ j : Fin n, V k j * Real.exp (u j) := by
          rw [Finset.sum_eq_single k]
          · simp only [↓reduceIte, mul_one, Real.exp_add, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j _; ring
          · intro i _ hik; simp [hik]
          · intro hk; exact False.elim (hk (Finset.mem_univ k))
        have hs2 : (∑ i : Fin n, ∑ j : Fin n, V i j * Real.exp (u i + u j) * (if j = k then (1 : ℝ) else 0)) =
            Real.exp (u k) * ∑ i : Fin n, V k i * Real.exp (u i) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_eq_single k]
          · simp only [↓reduceIte, mul_one, Real.exp_add, hsym i k]
            ring
          · intro j _ hjk; simp [hjk]
          · intro hk; exact False.elim (hk (Finset.mem_univ k))
        rw [hs1, hs2]
        ring
      rwa [heq_val] at hsum
    have hσ_deriv : HasDerivAt
        (fun t : ℝ => ∑ i : Fin n, σ i * Real.exp (Function.update u k t i))
        (σ k * Real.exp (u k)) (u k) := by
      have hcell : ∀ i : Fin n,
          HasDerivAt (fun t : ℝ => σ i * Real.exp (Function.update u k t i))
            (σ i * Real.exp (u i) * (if i = k then 1 else 0)) (u k) := by
        intro i
        by_cases hik : i = k
        · subst hik
          simp only [Function.update_self, ↓reduceIte, mul_one]
          exact (Real.hasDerivAt_exp (u i)).const_mul (σ i)
        · simp only [Function.update_of_ne hik, hik, ↓reduceIte, mul_zero]
          exact hasDerivAt_const (u k) (σ i * Real.exp (u i))
      have hsum := hasDerivAt_sum_finset Finset.univ (fun i _ => hcell i)
      have heq_val : (∑ i : Fin n, σ i * Real.exp (u i) * (if i = k then (1 : ℝ) else 0)) =
          σ k * Real.exp (u k) := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hik; simp [hik]
        · intro hk; exact False.elim (hk (Finset.mem_univ k))
      rwa [heq_val] at hsum
    have hb_deriv : HasDerivAt
        (fun t : ℝ => ∑ i : Fin n, b i * Function.update u k t i)
        (b k) (u k) := by
      have hcell : ∀ i : Fin n,
          HasDerivAt (fun t : ℝ => b i * Function.update u k t i)
            (b i * (if i = k then 1 else 0)) (u k) := by
        intro i
        by_cases hik : i = k
        · subst hik
          simp only [Function.update_self, ↓reduceIte]
          simpa using (hasDerivAt_id (u i)).const_mul (b i)
        · simp only [Function.update_of_ne hik, hik, ↓reduceIte, mul_zero]
          exact hasDerivAt_const (u k) (b i * u i)
      have hsum := hasDerivAt_sum_finset Finset.univ (fun i _ => hcell i)
      have heq_val : (∑ i : Fin n, b i * (if i = k then (1 : ℝ) else 0)) = b k := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hik; simp [hik]
        · intro hk; exact False.elim (hk (Finset.mem_univ k))
      rwa [heq_val] at hsum
    unfold LogConePsi
    have hcomb := ((hV_deriv.const_mul (1 / 2 : ℝ)).add hσ_deriv).sub hb_deriv
    have heq_comb : (1 / 2 : ℝ) * (2 * Real.exp (u k) * ∑ j : Fin n, V k j * Real.exp (u j)) +
        σ k * Real.exp (u k) - b k =
        Real.exp (u k) * (σ k + ∑ j : Fin n, V k j * Real.exp (u j)) - b k := by ring
    rwa [heq_comb] at hcomb
  constructor
  · intro h0 k
    have heq : Real.exp (u k) * (σ k + ∑ j : Fin n, V k j * Real.exp (u j)) - b k = 0 :=
      (hderiv_each k).unique (h0 k)
    have hden_pos : 0 < σ k + ∑ j : Fin n, V k j * Real.exp (u j) := by
      have hnn : 0 ≤ ∑ j : Fin n, V k j * Real.exp (u j) :=
        Finset.sum_nonneg (fun j _ => mul_nonneg (hV k j) (le_of_lt (Real.exp_pos (u j))))
      linarith [hσ k]
    rw [div_eq_iff hden_pos.ne']
    linarith
  · intro hfix k
    have hden_pos : 0 < σ k + ∑ j : Fin n, V k j * Real.exp (u j) := by
      have hnn : 0 ≤ ∑ j : Fin n, V k j * Real.exp (u j) :=
        Finset.sum_nonneg (fun j _ => mul_nonneg (hV k j) (le_of_lt (Real.exp_pos (u j))))
      linarith [hσ k]
    have hbk : b k = Real.exp (u k) * (σ k + ∑ j : Fin n, V k j * Real.exp (u j)) :=
      (div_eq_iff hden_pos.ne').1 (hfix k)
    have hzero : Real.exp (u k) * (σ k + ∑ j : Fin n, V k j * Real.exp (u j)) - b k = 0 := by
      linarith
    simpa [hzero] using hderiv_each k

end DivNormSandwichAndRefutation

end

#print axioms DivNormSandwichAndRefutation.GenSys.F2_monotone
#print axioms DivNormSandwichAndRefutation.GenSys.orbit_sandwiched_even
#print axioms DivNormSandwichAndRefutation.GenSys.orbit_sandwiched_odd
#print axioms DivNormSandwichAndRefutation.GenSys.extreme_limits_period2_and_bounds
#print axioms DivNormSandwichAndRefutation.GenSys.global_convergence_iff_extreme_limits_eq
#print axioms DivNormSandwichAndRefutation.vpos_unique_fixpt_local_stable_period2_refutation
#print axioms DivNormSandwichAndRefutation.euclidean_phi_not_convex_witness
#print axioms DivNormSandwichAndRefutation.log_cone_psi_strict_convex
#print axioms DivNormSandwichAndRefutation.log_cone_psi_stationary_iff_fixed_point
