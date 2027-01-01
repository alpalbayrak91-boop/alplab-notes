import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Divisive Normalization & Thompson Part Metric over ℝ (0 < p ≤ 1)

Single-module Mathlib Lean 4 certificate closing:
1. Unified Thompson contraction over ℝ for all 0 < p ≤ 1 with factor p · q_{W,p} < 1,
   via the elementary inequality e^u ≥ 1 + u (zero calculus/MVT dependencies).
2. Exact recovery of q_W at p = 1.
3. Existence & uniqueness of the positive fixed point x* ∈ [L, F(L)] ⊆ ℝ_{>0}^n,
   global convergence from every x₀ ∈ ℝ_{>0}^n, and explicit 1-step, 2-step (x₀-independent),
   and 3-step (tightened q_L) geometric rate bounds.
4. Non-asymptotic two-sided analytic sharpness sandwich and exact limit p · q_{U,p} at x = U.
-/

set_option linter.unusedSectionVars false

open scoped BigOperators
open Filter Topology

noncomputable section

namespace DivNormReal

structure System (n : ℕ) [NeZero n] where
  b : Fin n → ℝ
  σ : Fin n → ℝ
  V : Fin n → Fin n → ℝ
  p : ℝ
  hb : ∀ i, 0 < b i
  hσ : ∀ i, 0 < σ i
  hV : ∀ i j, 0 ≤ V i j
  hp_pos : 0 < p
  hp_le : p ≤ 1

variable {n : ℕ} [NeZero n]

def dT (x y : Fin n → ℝ) : ℝ :=
  dist (fun i => Real.log (x i)) (fun i => Real.log (y i))

lemma dT_nonneg (x y : Fin n → ℝ) : 0 ≤ dT x y := dist_nonneg

lemma abs_log_sub_le_dT (x y : Fin n → ℝ) (i : Fin n) :
    |Real.log (x i) - Real.log (y i)| ≤ dT x y := by
  simpa [dT, Real.dist_eq] using dist_le_pi_dist (fun j => Real.log (x j)) (fun j => Real.log (y j)) i

lemma dT_le_iff {x y : Fin n → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    dT x y ≤ c ↔ ∀ i, |Real.log (x i) - Real.log (y i)| ≤ c := by
  simpa [dT, Real.dist_eq] using
    dist_pi_le_iff (f := fun j => Real.log (x j)) (g := fun j => Real.log (y j)) hc

lemma dT_eq_zero_imp_eq {x y : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (h : dT x y = 0) : x = y := by
  funext i
  have hlog : Real.log (x i) = Real.log (y i) := by
    have h0 : |Real.log (x i) - Real.log (y i)| ≤ 0 := by
      simpa [h] using abs_log_sub_le_dT x y i
    linarith [abs_nonpos_iff.mp h0]
  have h1 := congrArg Real.exp hlog
  simpa [Real.exp_log (hx i), Real.exp_log (hy i)] using h1

lemma dT_le_of_mem_box {L U x y : Fin n → ℝ}
    (hL : ∀ i, 0 < L i) (hxL : ∀ i, L i ≤ x i) (hxU : ∀ i, x i ≤ U i)
    (hyL : ∀ i, L i ≤ y i) (hyU : ∀ i, y i ≤ U i) :
    dT x y ≤ dT L U := by
  rw [dT_le_iff (dT_nonneg L U)]
  intro i
  have hLx : Real.log (L i) ≤ Real.log (x i) := Real.log_le_log (hL i) (hxL i)
  have hxU' : Real.log (x i) ≤ Real.log (U i) :=
    Real.log_le_log (lt_of_lt_of_le (hL i) (hxL i)) (hxU i)
  have hLy : Real.log (L i) ≤ Real.log (y i) := Real.log_le_log (hL i) (hyL i)
  have hyU' : Real.log (y i) ≤ Real.log (U i) :=
    Real.log_le_log (lt_of_lt_of_le (hL i) (hyL i)) (hyU i)
  have hLU : |Real.log (L i) - Real.log (U i)| = Real.log (U i) - Real.log (L i) := by
    rw [abs_of_nonpos (by linarith)]
    ring
  have habs : |Real.log (x i) - Real.log (y i)| ≤ Real.log (U i) - Real.log (L i) := by
    rw [abs_le]
    constructor <;> linarith
  calc
    |Real.log (x i) - Real.log (y i)| ≤ Real.log (U i) - Real.log (L i) := habs
    _ = |Real.log (L i) - Real.log (U i)| := hLU.symm
    _ ≤ dT L U := abs_log_sub_le_dT L U i

/-- Elementary one-sided log contraction via e^u ≥ 1 + u (zero calculus). -/
lemma log_add_contraction_one_side {σ M s1 s2 r : ℝ}
    (hσ : 0 < σ) (hM : 0 ≤ M) (hs1_nn : 0 ≤ s1) (hs2_nn : 0 ≤ s2)
    (hs1_M : s1 ≤ M) (hr : 0 ≤ r) (h12 : s1 ≤ Real.exp r * s2) :
    Real.log (σ + s1) - Real.log (σ + s2) ≤ (M / (σ + M)) * r := by
  set θ := M / (σ + M)
  have hdenM : 0 < σ + M := by linarith
  have h1 : Real.exp (-r) * s1 ≤ s2 := by
    have hmul := mul_le_mul_of_nonneg_left h12 (le_of_lt (Real.exp_pos (-r)))
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
    exact hmul
  have hexp1 : 1 + θ * r ≤ Real.exp (θ * r) := by linarith [Real.add_one_le_exp (θ * r)]
  have hexp2 : 1 + (θ - 1) * r ≤ Real.exp ((θ - 1) * r) := by
    linarith [Real.add_one_le_exp ((θ - 1) * r)]
  have hkey : σ + s1 ≤ Real.exp (θ * r) * (σ + s2) := by
    have hstep1 : Real.exp (θ * r) * (σ + Real.exp (-r) * s1) ≤ Real.exp (θ * r) * (σ + s2) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (Real.exp_pos _))
    have hstep2 : Real.exp (θ * r) * (σ + Real.exp (-r) * s1) =
        σ * Real.exp (θ * r) + s1 * Real.exp ((θ - 1) * r) := by
      rw [mul_add, mul_comm (Real.exp (θ * r)) σ, ← mul_assoc, ← Real.exp_add]
      have harg : θ * r + -r = (θ - 1) * r := by ring
      rw [harg, mul_comm _ s1]
    have hstep3 : σ * (1 + θ * r) + s1 * (1 + (θ - 1) * r) ≤
        σ * Real.exp (θ * r) + s1 * Real.exp ((θ - 1) * r) :=
      add_le_add (mul_le_mul_of_nonneg_left hexp1 (le_of_lt hσ))
        (mul_le_mul_of_nonneg_left hexp2 hs1_nn)
    have hdiff : σ * θ + s1 * (θ - 1) = σ * (M - s1) / (σ + M) := by
      dsimp only [θ]
      field_simp [hdenM.ne']
      ring
    have hnn : 0 ≤ r * (σ * θ + s1 * (θ - 1)) := by
      rw [hdiff]
      exact mul_nonneg hr (div_nonneg (mul_nonneg (le_of_lt hσ) (by linarith)) (le_of_lt hdenM))
    have hlin : σ + s1 ≤ σ * (1 + θ * r) + s1 * (1 + (θ - 1) * r) := by linarith
    linarith
  have hpos1 : 0 < σ + s1 := by linarith
  have hpos2 : 0 < σ + s2 := by linarith
  have hdiv : (σ + s1) / (σ + s2) ≤ Real.exp (θ * r) := (div_le_iff₀ hpos2).2 hkey
  have hlog : Real.log ((σ + s1) / (σ + s2)) ≤ θ * r := by
    calc Real.log ((σ + s1) / (σ + s2)) ≤ Real.log (Real.exp (θ * r)) :=
          Real.log_le_log (div_pos hpos1 hpos2) hdiv
      _ = θ * r := Real.log_exp (θ * r)
  rwa [Real.log_div hpos1.ne' hpos2.ne'] at hlog

lemma log_add_contraction {σ M s1 s2 r : ℝ}
    (hσ : 0 < σ) (hM : 0 ≤ M) (hs1_nn : 0 ≤ s1) (hs2_nn : 0 ≤ s2)
    (hs1_M : s1 ≤ M) (hs2_M : s2 ≤ M) (hr : 0 ≤ r)
    (h12 : s1 ≤ Real.exp r * s2) (h21 : s2 ≤ Real.exp r * s1) :
    |Real.log (σ + s1) - Real.log (σ + s2)| ≤ (M / (σ + M)) * r := by
  rw [abs_le]
  constructor
  · linarith [log_add_contraction_one_side hσ hM hs2_nn hs1_nn hs2_M hr h21]
  · exact log_add_contraction_one_side hσ hM hs1_nn hs2_nn hs1_M hr h12

namespace System

variable (sys : System n)

def S (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, sys.V i j * (x j) ^ sys.p

def F (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  sys.b i / (sys.σ i + sys.S x i)

def U : Fin n → ℝ := fun i => sys.b i / sys.σ i

def L : Fin n → ℝ := sys.F sys.U

def q (W : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => sys.S W i / (sys.σ i + sys.S W i))

lemma S_nonneg {x : Fin n → ℝ} (hx : ∀ j, 0 < x j) (i : Fin n) : 0 ≤ sys.S x i := by
  unfold S
  exact Finset.sum_nonneg (fun j _ =>
    mul_nonneg (sys.hV i j) (le_of_lt (Real.rpow_pos_of_pos (hx j) sys.p)))

lemma S_mono {x y : Fin n → ℝ} (hx : ∀ j, 0 < x j) (hxy : ∀ j, x j ≤ y j) (i : Fin n) :
    sys.S x i ≤ sys.S y i := by
  unfold S
  exact Finset.sum_le_sum (fun j _ =>
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (le_of_lt (hx j)) (hxy j) (le_of_lt sys.hp_pos))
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

lemma U_pos (i : Fin n) : 0 < sys.U i := div_pos (sys.hb i) (sys.hσ i)

lemma L_pos (i : Fin n) : 0 < sys.L i := sys.F_pos sys.U_pos i

lemma L_le_U (i : Fin n) : sys.L i ≤ sys.U i := sys.F_le_U sys.U_pos i

lemma F_L_pos (i : Fin n) : 0 < sys.F sys.L i := sys.F_pos sys.L_pos i

lemma F_L_le_U (i : Fin n) : sys.F sys.L i ≤ sys.U i := sys.F_le_U sys.L_pos i

lemma L_le_F_L (i : Fin n) : sys.L i ≤ sys.F sys.L i := sys.F_antitone sys.L_pos sys.L_le_U i

lemma F_iterate_pos {x : Fin n → ℝ} (hx : ∀ j, 0 < x j) :
    ∀ k i, 0 < sys.F^[k] x i
  | 0, i => hx i
  | k + 1, i => by
    rw [Function.iterate_succ_apply']
    exact sys.F_pos (F_iterate_pos hx k) i

lemma two_step_trapping {x : Fin n → ℝ} (hx : ∀ j, 0 < x j) (i : Fin n) :
    sys.L i ≤ sys.F (sys.F x) i ∧ sys.F (sys.F x) i ≤ sys.U i :=
  ⟨sys.F_antitone (sys.F_pos hx) (sys.F_le_U hx) i, sys.F_le_U (sys.F_pos hx) i⟩

lemma box_invariant {x : Fin n → ℝ} (hxL : ∀ j, sys.L j ≤ x j) (hxU : ∀ j, x j ≤ sys.U j)
    (i : Fin n) : sys.L i ≤ sys.F x i ∧ sys.F x i ≤ sys.F sys.L i :=
  ⟨sys.F_antitone (fun j => lt_of_lt_of_le (sys.L_pos j) (hxL j)) hxU i,
   sys.F_antitone sys.L_pos hxL i⟩

lemma q_nonneg {W : Fin n → ℝ} (hW : ∀ j, 0 < W j) : 0 ≤ sys.q W := by
  let i0 : Fin n := ⟨0, NeZero.pos n⟩
  have h0 : 0 ≤ sys.S W i0 / (sys.σ i0 + sys.S W i0) :=
    div_nonneg (sys.S_nonneg hW i0) (by linarith [sys.hσ i0, sys.S_nonneg hW i0])
  exact le_trans h0 (Finset.le_sup' (f := fun i => sys.S W i / (sys.σ i + sys.S W i)) (Finset.mem_univ i0))

lemma q_lt_one {W : Fin n → ℝ} (hW : ∀ j, 0 < W j) : sys.q W < 1 := by
  unfold q
  rw [Finset.sup'_lt_iff]
  intro i _
  have hden : 0 < sys.σ i + sys.S W i := by linarith [sys.hσ i, sys.S_nonneg hW i]
  rw [div_lt_one hden]
  linarith [sys.hσ i]

lemma pq_nonneg {W : Fin n → ℝ} (hW : ∀ j, 0 < W j) : 0 ≤ sys.p * sys.q W :=
  mul_nonneg (le_of_lt sys.hp_pos) (sys.q_nonneg hW)

lemma pq_lt_one {W : Fin n → ℝ} (hW : ∀ j, 0 < W j) : sys.p * sys.q W < 1 := by
  calc
    sys.p * sys.q W ≤ 1 * sys.q W := mul_le_mul_of_nonneg_right sys.hp_le (sys.q_nonneg hW)
    _ = sys.q W := one_mul _
    _ < 1 := sys.q_lt_one hW

/-- At p = 1, the generalized factor p · q_{W,p} recovers q_W verbatim. -/
theorem p_eq_one_recovers_qW (hp1 : sys.p = 1) (W : Fin n → ℝ) :
    sys.p * sys.q W =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i => (∑ j : Fin n, sys.V i j * W j) / (sys.σ i + ∑ j : Fin n, sys.V i j * W j)) := by
  simp [q, S, hp1]

/-- Unified Thompson contraction for all 0 < p ≤ 1 on any upper box (0, W]. -/
theorem dT_contraction_general {W x y : Fin n → ℝ}
    (hW : ∀ j, 0 < W j) (hx : ∀ j, 0 < x j) (hy : ∀ j, 0 < y j)
    (hxW : ∀ j, x j ≤ W j) (hyW : ∀ j, y j ≤ W j) :
    dT (sys.F x) (sys.F y) ≤ (sys.p * sys.q W) * dT x y := by
  have hd : 0 ≤ dT x y := dT_nonneg x y
  rw [dT_le_iff (mul_nonneg (sys.pq_nonneg hW) hd)]
  intro i
  have hS_ratio : ∀ {u v : Fin n → ℝ}, (∀ j, 0 < u j) → (∀ j, 0 < v j) →
      (∀ j, Real.log (u j) - Real.log (v j) ≤ dT x y) →
      sys.S u i ≤ Real.exp (sys.p * dT x y) * sys.S v i := by
    intro u v hu hv hlog
    unfold S
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have huv : u j ≤ Real.exp (dT x y) * v j := by
      have h1 : Real.log (u j) ≤ dT x y + Real.log (v j) := by linarith [hlog j]
      have h2 := Real.exp_le_exp.2 h1
      rwa [Real.exp_log (hu j), Real.exp_add, Real.exp_log (hv j)] at h2
    have hrpow : (u j) ^ sys.p ≤ Real.exp (sys.p * dT x y) * (v j) ^ sys.p := by
      calc
        (u j) ^ sys.p ≤ (Real.exp (dT x y) * v j) ^ sys.p :=
          Real.rpow_le_rpow (le_of_lt (hu j)) huv (le_of_lt sys.hp_pos)
        _ = (Real.exp (dT x y)) ^ sys.p * (v j) ^ sys.p :=
          Real.mul_rpow (le_of_lt (Real.exp_pos _)) (le_of_lt (hv j))
        _ = Real.exp (sys.p * dT x y) * (v j) ^ sys.p := by
          rw [← Real.exp_mul, mul_comm (dT x y) sys.p]
    have hmul := mul_le_mul_of_nonneg_left hrpow (sys.hV i j)
    linarith
  have h12 : sys.S x i ≤ Real.exp (sys.p * dT x y) * sys.S y i :=
    hS_ratio hx hy (fun j => (abs_le.1 (abs_log_sub_le_dT x y j)).2)
  have h21 : sys.S y i ≤ Real.exp (sys.p * dT x y) * sys.S x i :=
    hS_ratio hy hx (fun j => by linarith [(abs_le.1 (abs_log_sub_le_dT x y j)).1])
  have hlogF : Real.log (sys.F x i) - Real.log (sys.F y i) =
      -(Real.log (sys.σ i + sys.S x i) - Real.log (sys.σ i + sys.S y i)) := by
    unfold F
    have hdx : 0 < sys.σ i + sys.S x i := by linarith [sys.hσ i, sys.S_nonneg hx i]
    have hdy : 0 < sys.σ i + sys.S y i := by linarith [sys.hσ i, sys.S_nonneg hy i]
    rw [Real.log_div (sys.hb i).ne' hdx.ne', Real.log_div (sys.hb i).ne' hdy.ne']
    ring
  rw [hlogF, abs_neg]
  have hmvt := log_add_contraction (sys.hσ i) (sys.S_nonneg hW i)
    (sys.S_nonneg hx i) (sys.S_nonneg hy i)
    (sys.S_mono hx hxW i) (sys.S_mono hy hyW i)
    (mul_nonneg (le_of_lt sys.hp_pos) hd) h12 h21
  have hqi : sys.S W i / (sys.σ i + sys.S W i) ≤ sys.q W :=
    Finset.le_sup' (f := fun k => sys.S W k / (sys.σ k + sys.S W k)) (Finset.mem_univ i)
  calc
    |Real.log (sys.σ i + sys.S x i) - Real.log (sys.σ i + sys.S y i)|
        ≤ (sys.S W i / (sys.σ i + sys.S W i)) * (sys.p * dT x y) := hmvt
    _ ≤ sys.q W * (sys.p * dT x y) :=
      mul_le_mul_of_nonneg_right hqi (mul_nonneg (le_of_lt sys.hp_pos) hd)
    _ = (sys.p * sys.q W) * dT x y := by ring

def G (u : Fin n → ℝ) : Fin n → ℝ :=
  fun i => Real.log (sys.F (fun j => Real.exp (u j)) i)

def logBox : Set (Fin n → ℝ) :=
  {u | ∀ i, Real.log (sys.L i) ≤ u i ∧ u i ≤ Real.log (sys.U i)}

lemma isClosed_logBox : IsClosed sys.logBox := by
  have h : sys.logBox = ⋂ i : Fin n, {u : Fin n → ℝ | u i ∈ Set.Icc (Real.log (sys.L i)) (Real.log (sys.U i))} := by
    ext u
    simp [logBox, Set.mem_Icc]
  rw [h]
  exact isClosed_iInter (fun i => isClosed_Icc.preimage (continuous_apply i))

lemma G_maps_logBox {u : Fin n → ℝ} (hu : u ∈ sys.logBox) : sys.G u ∈ sys.logBox := by
  intro i
  have hxL : ∀ j, sys.L j ≤ Real.exp (u j) := fun j => by
    simpa [Real.exp_log (sys.L_pos j)] using Real.exp_le_exp.2 (hu j).1
  have hxU : ∀ j, Real.exp (u j) ≤ sys.U j := fun j => by
    simpa [Real.exp_log (sys.U_pos j)] using Real.exp_le_exp.2 (hu j).2
  have hinv := sys.box_invariant hxL hxU i
  have hFpos : 0 < sys.F (fun j => Real.exp (u j)) i :=
    sys.F_pos (fun j => Real.exp_pos (u j)) i
  exact ⟨Real.log_le_log (sys.L_pos i) hinv.1,
         Real.log_le_log hFpos (le_trans hinv.2 (sys.F_L_le_U i))⟩

lemma G_contraction_on_logBox {u v : Fin n → ℝ} (hu : u ∈ sys.logBox) (hv : v ∈ sys.logBox) :
    dist (sys.G u) (sys.G v) ≤ (sys.p * sys.q sys.U) * dist u v := by
  have hxU : ∀ j, Real.exp (u j) ≤ sys.U j := fun j => by
    simpa [Real.exp_log (sys.U_pos j)] using Real.exp_le_exp.2 (hu j).2
  have hyU : ∀ j, Real.exp (v j) ≤ sys.U j := fun j => by
    simpa [Real.exp_log (sys.U_pos j)] using Real.exp_le_exp.2 (hv j).2
  have h := sys.dT_contraction_general sys.U_pos
    (fun j => Real.exp_pos (u j)) (fun j => Real.exp_pos (v j)) hxU hyU
  have h1 : dT (sys.F (fun j => Real.exp (u j))) (sys.F (fun j => Real.exp (v j))) =
      dist (sys.G u) (sys.G v) := rfl
  have h2 : dT (fun j => Real.exp (u j)) (fun j => Real.exp (v j)) = dist u v := by
    unfold dT
    simp only [Real.log_exp]
  rwa [h1, h2] at h

lemma G_iterate_mem_logBox {u : Fin n → ℝ} (hu : u ∈ sys.logBox) :
    ∀ k, sys.G^[k] u ∈ sys.logBox
  | 0 => hu
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact sys.G_maps_logBox (G_iterate_mem_logBox hu k)

/-- Existence of a positive fixed point inside [L, U] via Banach/Cauchy completeness on ℝ^n. -/
theorem exists_fixed_point_in_box :
    ∃ x : Fin n → ℝ, (∀ i, sys.L i ≤ x i ∧ x i ≤ sys.U i) ∧ sys.F x = x := by
  let u0 : Fin n → ℝ := fun i => Real.log (sys.L i)
  have hu0 : u0 ∈ sys.logBox := fun i => ⟨le_rfl, Real.log_le_log (sys.L_pos i) (sys.L_le_U i)⟩
  let seq : ℕ → Fin n → ℝ := fun k => sys.G^[k] u0
  have hmem : ∀ k, seq k ∈ sys.logBox := G_iterate_mem_logBox sys hu0
  have hstep : ∀ k, dist (seq k) (seq (k + 1)) ≤ dist u0 (sys.G u0) * (sys.p * sys.q sys.U) ^ k := by
    intro k
    induction k with
    | zero => simp [seq]
    | succ k ih =>
      have h1 : seq (k + 1) = sys.G (seq k) := Function.iterate_succ_apply' sys.G k u0
      have h2 : seq (k + 2) = sys.G (seq (k + 1)) := Function.iterate_succ_apply' sys.G (k + 1) u0
      rw [h1, h2]
      calc
        dist (sys.G (seq k)) (sys.G (seq (k + 1)))
            ≤ (sys.p * sys.q sys.U) * dist (seq k) (seq (k + 1)) :=
          sys.G_contraction_on_logBox (hmem k) (hmem (k + 1))
        _ ≤ (sys.p * sys.q sys.U) * (dist u0 (sys.G u0) * (sys.p * sys.q sys.U) ^ k) :=
          mul_le_mul_of_nonneg_left ih (sys.pq_nonneg sys.U_pos)
        _ = dist u0 (sys.G u0) * (sys.p * sys.q sys.U) ^ (k + 1) := by ring
  have hcauchy : CauchySeq seq :=
    cauchySeq_of_le_geometric (sys.p * sys.q sys.U) (dist u0 (sys.G u0))
      (sys.pq_lt_one sys.U_pos) hstep
  obtain ⟨u_star, hu_tendsto⟩ := CompleteSpace.complete hcauchy
  have hu_t : Tendsto seq atTop (nhds u_star) := hu_tendsto
  have hu_star_mem : u_star ∈ sys.logBox :=
    sys.isClosed_logBox.mem_of_tendsto hu_t (Eventually.of_forall hmem)
  have hG_tendsto : Tendsto (fun k => sys.G (seq k)) atTop (nhds (sys.G u_star)) := by
    rw [Metric.tendsto_atTop] at hu_t ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu_t ε hε
    refine ⟨N, fun k hk => ?_⟩
    have hcon := sys.G_contraction_on_logBox (hmem k) hu_star_mem
    have hlt : dist (seq k) u_star < ε := hN k hk
    have hle : (sys.p * sys.q sys.U) * dist (seq k) u_star ≤ 1 * dist (seq k) u_star :=
      mul_le_mul_of_nonneg_right (le_of_lt (sys.pq_lt_one sys.U_pos)) dist_nonneg
    linarith
  have hshift_tendsto : Tendsto (fun k => sys.G (seq k)) atTop (nhds u_star) := by
    have hfun : (fun k => sys.G (seq k)) = fun k => seq (k + 1) := by
      funext k
      exact (Function.iterate_succ_apply' sys.G k u0).symm
    rw [hfun]
    exact hu_t.comp (tendsto_add_atTop_nat 1)
  have hGu : sys.G u_star = u_star := tendsto_nhds_unique hG_tendsto hshift_tendsto
  refine ⟨fun i => Real.exp (u_star i), ?_, ?_⟩
  · intro i
    exact ⟨by simpa [Real.exp_log (sys.L_pos i)] using Real.exp_le_exp.2 (hu_star_mem i).1,
           by simpa [Real.exp_log (sys.U_pos i)] using Real.exp_le_exp.2 (hu_star_mem i).2⟩
  · funext i
    have h1 := congrArg (fun f => Real.exp (f i)) hGu
    simpa [G, Real.exp_log (sys.F_pos (fun j => Real.exp_pos (u_star j)) i)] using h1

/-- Master Theorem: Unique positive fixed point over ℝ, global convergence from every
    x₀ ∈ ℝ_{>0}^n, and explicit 1-step, 2-step (x₀-independent), and 3-step (q_L) rate bounds. -/
theorem exists_unique_fixed_point_and_global_convergence :
    ∃ x_star : Fin n → ℝ,
      (∀ i, sys.L i ≤ x_star i ∧ x_star i ≤ sys.F sys.L i) ∧
      sys.F x_star = x_star ∧
      (∀ y : Fin n → ℝ, (∀ i, 0 < y i) → sys.F y = y → y = x_star) ∧
      (∀ x0 : Fin n → ℝ, (∀ i, 0 < x0 i) →
        (∀ k ≥ 1, dT (sys.F^[k] x0) x_star ≤ (sys.p * sys.q sys.U) ^ (k - 1) * dT (sys.F x0) x_star) ∧
        (∀ k ≥ 2, dT (sys.F^[k] x0) x_star ≤ (sys.p * sys.q sys.U) ^ (k - 2) * dT sys.L sys.U) ∧
        (∀ k ≥ 3, dT (sys.F^[k] x0) x_star ≤ (sys.p * sys.q (sys.F sys.L)) ^ (k - 3) * dT sys.L (sys.F sys.L)) ∧
        Tendsto (fun k => dT (sys.F^[k] x0) x_star) atTop (nhds 0) ∧
        ∀ i, Tendsto (fun k => sys.F^[k] x0 i) atTop (nhds (x_star i))) := by
  obtain ⟨x_star, hx_box, hFx⟩ := sys.exists_fixed_point_in_box
  have hx_pos : ∀ i, 0 < x_star i := fun i => lt_of_lt_of_le (sys.L_pos i) (hx_box i).1
  have hx_tight : ∀ i, sys.L i ≤ x_star i ∧ x_star i ≤ sys.F sys.L i := fun i => by
    have hinv := sys.box_invariant (fun j => (hx_box j).1) (fun j => (hx_box j).2) i
    simpa [hFx] using hinv
  have huniq : ∀ y : Fin n → ℝ, (∀ i, 0 < y i) → sys.F y = y → y = x_star := by
    intro y hy hFy
    have hyU : ∀ i, y i ≤ sys.U i := fun i => by
      simpa [hFy] using sys.F_le_U hy i
    have hcon := sys.dT_contraction_general sys.U_pos hy hx_pos hyU (fun i => (hx_box i).2)
    rw [hFy, hFx] at hcon
    have hlt := sys.pq_lt_one sys.U_pos
    have h0 : dT y x_star = 0 := by nlinarith [dT_nonneg y x_star]
    exact dT_eq_zero_imp_eq hy hx_pos h0
  refine ⟨x_star, hx_tight, hFx, huniq, ?_⟩
  intro x0 hx0
  have hF_le_U_pos : ∀ k ≥ 1, ∀ i, sys.F^[k] x0 i ≤ sys.U i := by
    intro k hk i
    cases k with
    | zero => omega
    | succ m =>
      rw [Function.iterate_succ_apply']
      exact sys.F_le_U (F_iterate_pos sys hx0 m) i
  have hF_in_LU : ∀ k ≥ 2, ∀ i, sys.L i ≤ sys.F^[k] x0 i ∧ sys.F^[k] x0 i ≤ sys.U i := by
    intro k hk i
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have hstep : sys.F^[m + 2] x0 = sys.F (sys.F (sys.F^[m] x0)) := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [hstep]
    exact sys.two_step_trapping (F_iterate_pos sys hx0 m) i
  have hF_in_LFL : ∀ k ≥ 3, ∀ i, sys.L i ≤ sys.F^[k] x0 i ∧ sys.F^[k] x0 i ≤ sys.F sys.L i := by
    intro k hk i
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
    have hstep : sys.F^[m + 3] x0 = sys.F (sys.F^[m + 2] x0) :=
      Function.iterate_succ_apply' sys.F (m + 2) x0
    rw [hstep]
    exact sys.box_invariant (fun j => (hF_in_LU (m + 2) (by omega) j).1)
      (fun j => (hF_in_LU (m + 2) (by omega) j).2) i
  have hrate1 : ∀ k ≥ 1, dT (sys.F^[k] x0) x_star ≤ (sys.p * sys.q sys.U) ^ (k - 1) * dT (sys.F x0) x_star := by
    intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    clear hk
    simp only [Nat.add_sub_cancel]
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep : sys.F^[m + 2] x0 = sys.F (sys.F^[m + 1] x0) :=
        Function.iterate_succ_apply' sys.F (m + 1) x0
      have hrew : dT (sys.F^[m + 2] x0) x_star = dT (sys.F (sys.F^[m + 1] x0)) (sys.F x_star) := by
        rw [hstep, hFx]
      rw [hrew]
      calc
        dT (sys.F (sys.F^[m + 1] x0)) (sys.F x_star)
            ≤ (sys.p * sys.q sys.U) * dT (sys.F^[m + 1] x0) x_star :=
          sys.dT_contraction_general sys.U_pos (F_iterate_pos sys hx0 (m + 1)) hx_pos
            (hF_le_U_pos (m + 1) (by omega)) (fun i => (hx_box i).2)
        _ ≤ (sys.p * sys.q sys.U) * ((sys.p * sys.q sys.U) ^ m * dT (sys.F x0) x_star) :=
          mul_le_mul_of_nonneg_left ih (sys.pq_nonneg sys.U_pos)
        _ = (sys.p * sys.q sys.U) ^ (m + 1) * dT (sys.F x0) x_star := by ring
  have hrate2 : ∀ k ≥ 2, dT (sys.F^[k] x0) x_star ≤ (sys.p * sys.q sys.U) ^ (k - 2) * dT sys.L sys.U := by
    intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    clear hk
    simp only [Nat.add_sub_cancel]
    induction m with
    | zero =>
      simp only [Nat.zero_add, pow_zero, one_mul]
      exact dT_le_of_mem_box sys.L_pos
        (fun i => (hF_in_LU 2 (by omega) i).1) (fun i => (hF_in_LU 2 (by omega) i).2)
        (fun i => (hx_box i).1) (fun i => (hx_box i).2)
    | succ m ih =>
      have hstep : sys.F^[m + 3] x0 = sys.F (sys.F^[m + 2] x0) :=
        Function.iterate_succ_apply' sys.F (m + 2) x0
      have hrew : dT (sys.F^[m + 3] x0) x_star = dT (sys.F (sys.F^[m + 2] x0)) (sys.F x_star) := by
        rw [hstep, hFx]
      rw [hrew]
      calc
        dT (sys.F (sys.F^[m + 2] x0)) (sys.F x_star)
            ≤ (sys.p * sys.q sys.U) * dT (sys.F^[m + 2] x0) x_star :=
          sys.dT_contraction_general sys.U_pos (F_iterate_pos sys hx0 (m + 2)) hx_pos
            (fun i => (hF_in_LU (m + 2) (by omega) i).2) (fun i => (hx_box i).2)
        _ ≤ (sys.p * sys.q sys.U) * ((sys.p * sys.q sys.U) ^ m * dT sys.L sys.U) :=
          mul_le_mul_of_nonneg_left ih (sys.pq_nonneg sys.U_pos)
        _ = (sys.p * sys.q sys.U) ^ (m + 1) * dT sys.L sys.U := by ring
  have hrate3 : ∀ k ≥ 3, dT (sys.F^[k] x0) x_star ≤ (sys.p * sys.q (sys.F sys.L)) ^ (k - 3) * dT sys.L (sys.F sys.L) := by
    intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
    clear hk
    simp only [Nat.add_sub_cancel]
    induction m with
    | zero =>
      simp only [Nat.zero_add, pow_zero, one_mul]
      exact dT_le_of_mem_box sys.L_pos
        (fun i => (hF_in_LFL 3 (by omega) i).1) (fun i => (hF_in_LFL 3 (by omega) i).2)
        (fun i => (hx_tight i).1) (fun i => (hx_tight i).2)
    | succ m ih =>
      have hstep : sys.F^[m + 4] x0 = sys.F (sys.F^[m + 3] x0) :=
        Function.iterate_succ_apply' sys.F (m + 3) x0
      have hrew : dT (sys.F^[m + 4] x0) x_star = dT (sys.F (sys.F^[m + 3] x0)) (sys.F x_star) := by
        rw [hstep, hFx]
      rw [hrew]
      calc
        dT (sys.F (sys.F^[m + 3] x0)) (sys.F x_star)
            ≤ (sys.p * sys.q (sys.F sys.L)) * dT (sys.F^[m + 3] x0) x_star :=
          sys.dT_contraction_general sys.F_L_pos (F_iterate_pos sys hx0 (m + 3)) hx_pos
            (fun i => (hF_in_LFL (m + 3) (by omega) i).2) (fun i => (hx_tight i).2)
        _ ≤ (sys.p * sys.q (sys.F sys.L)) * ((sys.p * sys.q (sys.F sys.L)) ^ m * dT sys.L (sys.F sys.L)) :=
          mul_le_mul_of_nonneg_left ih (sys.pq_nonneg sys.F_L_pos)
        _ = (sys.p * sys.q (sys.F sys.L)) ^ (m + 1) * dT sys.L (sys.F sys.L) := by ring
  have hdT_tendsto : Tendsto (fun k => dT (sys.F^[k] x0) x_star) atTop (nhds 0) := by
    have hpow : Tendsto (fun m : ℕ => (sys.p * sys.q sys.U) ^ m * dT (sys.F x0) x_star) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sys.pq_nonneg sys.U_pos) (sys.pq_lt_one sys.U_pos)).mul_const (dT (sys.F x0) x_star)
    have hpow_shift : Tendsto (fun k : ℕ => (sys.p * sys.q sys.U) ^ (k - 1) * dT (sys.F x0) x_star) atTop (nhds 0) :=
      hpow.comp (tendsto_sub_atTop_nat 1)
    exact squeeze_zero' (Eventually.of_forall (fun k => dT_nonneg _ _))
      (eventually_atTop.2 ⟨1, hrate1⟩) hpow_shift
  have hcoord : ∀ i, Tendsto (fun k => sys.F^[k] x0 i) atTop (nhds (x_star i)) := by
    intro i
    have hlog_sub : Tendsto (fun k => Real.log (sys.F^[k] x0 i) - Real.log (x_star i)) atTop (nhds 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      exact squeeze_zero (fun k => abs_nonneg _)
        (fun k => abs_log_sub_le_dT (sys.F^[k] x0) x_star i) hdT_tendsto
    have hlog : Tendsto (fun k => Real.log (sys.F^[k] x0 i)) atTop (nhds (Real.log (x_star i))) := by
      have := hlog_sub.add_const (Real.log (x_star i))
      simpa using this
    have hexp := (Real.continuous_exp.tendsto _).comp hlog
    have heq : (fun k => Real.exp (Real.log (sys.F^[k] x0 i))) = fun k => sys.F^[k] x0 i := by
      funext k
      exact Real.exp_log (F_iterate_pos sys hx0 k i)
    simpa [Function.comp_def, heq, Real.exp_log (hx_pos i)] using hexp
  exact ⟨hrate1, hrate2, hrate3, hdT_tendsto, hcoord⟩

end System

/-- Non-asymptotic two-sided analytic sharpness sandwich and exact right-hand limit p · q_{U,p}
    at x = U for every 0 < p ≤ 1 (zero calculus dependencies). -/
theorem sharpness_at_U {b σ v p : ℝ} (hb : 0 < b) (hσ : 0 < σ) (hv : 0 ≤ v) (hp : 0 < p) :
    let U := b / σ
    let q := v * U ^ p / (σ + v * U ^ p)
    let g : ℝ → ℝ := fun ε =>
      Real.log (b / (σ + v * (U * Real.exp (-ε)) ^ p)) - Real.log (b / (σ + v * U ^ p))
    (∀ ε > 0, (p * q) / (1 + (1 + q) * p * ε) ≤ g ε / ε ∧ g ε / ε ≤ p * q) ∧
    Tendsto (fun ε => g ε / ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds (p * q)) := by
  intro U q g
  have hU_pos : 0 < U := div_pos hb hσ
  have hUp_pos : 0 < U ^ p := Real.rpow_pos_of_pos hU_pos p
  set A := v * U ^ p
  have hA_nn : 0 ≤ A := mul_nonneg hv (le_of_lt hUp_pos)
  have hdenA : 0 < σ + A := by linarith
  have hq_nn : 0 ≤ q := div_nonneg hA_nn (le_of_lt hdenA)
  have hbounds : ∀ ε > 0, (p * q) / (1 + (1 + q) * p * ε) ≤ g ε / ε ∧ g ε / ε ≤ p * q := by
    intro ε hε
    have hpow : (U * Real.exp (-ε)) ^ p = U ^ p * Real.exp (-p * ε) := by
      rw [Real.mul_rpow (le_of_lt hU_pos) (le_of_lt (Real.exp_pos (-ε))), ← Real.exp_mul]
      ring_nf
    have hAe_nn : 0 ≤ A * Real.exp (-p * ε) := mul_nonneg hA_nn (le_of_lt (Real.exp_pos _))
    have hden_e : 0 < σ + A * Real.exp (-p * ε) := by linarith
    have hg_eq : g ε = Real.log (σ + A) - Real.log (σ + A * Real.exp (-p * ε)) := by
      have h1 : v * (U * Real.exp (-ε)) ^ p = A * Real.exp (-p * ε) := by
        rw [hpow]; dsimp only [A]; ring
      dsimp only [g]
      rw [h1, Real.log_div hb.ne' hden_e.ne', Real.log_div hb.ne' hdenA.ne']
      ring
    constructor
    · have hpe_pos : 0 < p * ε := mul_pos hp hε
      have hexp_ge : 1 + p * ε ≤ Real.exp (p * ε) := by linarith [Real.add_one_le_exp (p * ε)]
      have h1pe_pos : 0 < 1 + p * ε := by linarith
      have hexp_neg_le : Real.exp (-p * ε) ≤ (1 + p * ε)⁻¹ := by
        rw [neg_mul, Real.exp_neg]
        exact inv_anti₀ h1pe_pos hexp_ge
      have h1sub : p * ε / (1 + p * ε) ≤ 1 - Real.exp (-p * ε) := by
        have hident : 1 - (1 + p * ε)⁻¹ = p * ε / (1 + p * ε) := by
          field_simp [h1pe_pos.ne']
          ring
        linarith
      have hexp_le_one : Real.exp (-p * ε) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have hden_le : σ + A * Real.exp (-p * ε) ≤ σ + A := by nlinarith
      set u := q * (p * ε / (1 + p * ε))
      have hu_nn : 0 ≤ u := mul_nonneg hq_nn (div_nonneg (le_of_lt hpe_pos) (le_of_lt h1pe_pos))
      have h1u_pos : 0 < 1 + u := by linarith
      have hratio_ge : 1 + u ≤ (σ + A) / (σ + A * Real.exp (-p * ε)) := by
        have hnum_nn : 0 ≤ A * (1 - Real.exp (-p * ε)) := mul_nonneg hA_nn (by linarith)
        have hfrac1 : A * (1 - Real.exp (-p * ε)) / (σ + A) ≤
            A * (1 - Real.exp (-p * ε)) / (σ + A * Real.exp (-p * ε)) :=
          div_le_div_of_nonneg_left hnum_nn hden_e hden_le
        have hfrac2 : u ≤ A * (1 - Real.exp (-p * ε)) / (σ + A) := by
          have : q * (p * ε / (1 + p * ε)) ≤ q * (1 - Real.exp (-p * ε)) :=
            mul_le_mul_of_nonneg_left h1sub hq_nn
          have hqeq : q * (1 - Real.exp (-p * ε)) = A * (1 - Real.exp (-p * ε)) / (σ + A) := by
            dsimp only [q]; ring
          linarith
        have hsplit : (σ + A) / (σ + A * Real.exp (-p * ε)) =
            1 + A * (1 - Real.exp (-p * ε)) / (σ + A * Real.exp (-p * ε)) := by
          field_simp [hden_e.ne']
          ring
        linarith
      have hlog_ge : u / (1 + u) ≤ Real.log (1 + u) := by
        have hle : (1 + u)⁻¹ ≤ Real.exp (-(u / (1 + u))) := by
          have h0 : 1 + -(u / (1 + u)) = (1 + u)⁻¹ := by
            field_simp [h1u_pos.ne']
            ring
          linarith [Real.add_one_le_exp (-(u / (1 + u)))]
        have hexp_le : Real.exp (u / (1 + u)) ≤ 1 + u := by
          rw [Real.exp_neg] at hle
          have := inv_anti₀ (inv_pos.2 h1u_pos) hle
          simpa using this
        calc u / (1 + u) = Real.log (Real.exp (u / (1 + u))) := (Real.log_exp _).symm
          _ ≤ Real.log (1 + u) := Real.log_le_log (Real.exp_pos _) hexp_le
      have hlog_g : Real.log (1 + u) ≤ g ε := by
        rw [hg_eq, ← Real.log_div hdenA.ne' hden_e.ne']
        exact Real.log_le_log h1u_pos hratio_ge
      have hu_simp : u / (1 + u) = (p * q * ε) / (1 + (1 + q) * p * ε) := by
        dsimp only [u]
        have hden_big : 0 < 1 + (1 + q) * p * ε := by
          have : 0 ≤ (1 + q) * p * ε := mul_nonneg (mul_nonneg (by linarith) (le_of_lt hp)) (le_of_lt hε)
          linarith
        field_simp [h1pe_pos.ne', hden_big.ne']
        ring
      have hge : (p * q * ε) / (1 + (1 + q) * p * ε) ≤ g ε := by linarith
      rw [le_div_iff₀ hε]
      have : (p * q) / (1 + (1 + q) * p * ε) * ε = (p * q * ε) / (1 + (1 + q) * p * ε) := by ring
      linarith
    · have h12 : A ≤ Real.exp (p * ε) * (A * Real.exp (-p * ε)) := by
        rw [← mul_assoc, mul_comm (Real.exp (p * ε)) A, mul_assoc, ← Real.exp_add]
        simp
      have hup := log_add_contraction_one_side hσ hA_nn hA_nn hAe_nn le_rfl (le_of_lt (mul_pos hp hε)) h12
      rw [hg_eq, div_le_iff₀ hε]
      have : (A / (σ + A)) * (p * ε) = p * q * ε := by dsimp only [q]; ring
      linarith
  refine ⟨hbounds, ?_⟩
  have hlow_tendsto : Tendsto (fun ε : ℝ => (p * q) / (1 + (1 + q) * p * ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (p * q)) := by
    have hden : Tendsto (fun ε : ℝ => 1 + (1 + q) * p * ε)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 + (1 + q) * p * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul (continuous_id.continuousWithinAt))
    have hdiv : Tendsto (fun ε : ℝ => (p * q) / (1 + (1 + q) * p * ε)) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((p * q) / (1 + (1 + q) * p * 0))) := (tendsto_const_nhds (x := p * q)).div hden (by norm_num)
    simpa using hdiv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tendsto tendsto_const_nhds
    (eventually_nhdsWithin_of_forall (fun ε hε => (hbounds ε hε).1))
    (eventually_nhdsWithin_of_forall (fun ε hε => (hbounds ε hε).2))

end DivNormReal

end

#print axioms DivNormReal.System.p_eq_one_recovers_qW
#print axioms DivNormReal.System.dT_contraction_general
#print axioms DivNormReal.System.exists_fixed_point_in_box
#print axioms DivNormReal.System.exists_unique_fixed_point_and_global_convergence
#print axioms DivNormReal.sharpness_at_U
