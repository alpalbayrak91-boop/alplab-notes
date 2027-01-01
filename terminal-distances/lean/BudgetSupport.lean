import Budget

/-! Exact finite deficit decomposition. At equality every positive demand
    is tight and every cut of positive effective mass is optimal. -/
namespace Terminals.STBudget
open TerminalLaw Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
universe u v w
variable {V : Type u} {I : Type v} {A : Type w}

/-- Exact identity for any normalized distribution, independently of signs. -/
theorem weighted_defect (pairs : Finset I) (states : Finset A)
    (x y : I → V) (w d : I → ℝ) (U : A → V → Bool) (p : A → ℝ)
    (a c M : ℝ) (prob : ∑ j ∈ states, p j = 1) :
    a * (∑ i ∈ pairs, w i) + c*M - (∑ i ∈ pairs, w i*d i) =
      (∑ i ∈ pairs, w i * ((a+c*(∑ j ∈ states, p j * sep (U j) (x i) (y i)))-d i)) +
      (∑ j ∈ states, (c * p j) * (M-(∑ i ∈ pairs, w i * sep (U j) (x i) (y i)))) := by
  let f (i : I) (j : A) := sep (U j) (x i) (y i)
  have he : (∑ i ∈ pairs, w i * (a + c * ∑ j ∈ states, p j * f i j)) =
      a * (∑ i ∈ pairs, w i) + c *
         ∑ j ∈ states, p j * (∑ i ∈ pairs, w i * f i j) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    · rw [Finset.sum_comm (s:=states)]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_congr rfl fun j _ => by ring
  have hc : (∑ j ∈ states, c * p j * M) = c*M := by
    rw [← sum_mul,← mul_sum,prob,mul_one]
  simp only [mul_sub, sum_sub_distrib]
  rw [hc,he]
  simp only [mul_assoc, ← mul_sum]
  unfold f
  ring

theorem weighted_eq_iff (pairs : Finset I) (states : Finset A)
    (x y : I → V) (w d : I → ℝ) (U : A → V → Bool) (p : A → ℝ)
    (a c M : ℝ)
    (hw : ∀ i ∈ pairs, 0 ≤ w i) (hp : ∀ j ∈ states, 0 ≤ p j)
    (prob : ∑ j ∈ states, p j = 1) (hc : 0 ≤ c)
    (bound : ∀ L : V → Bool, ∑ i ∈ pairs, w i * sep L (x i) (y i) ≤ M)
    (dom : ∀ i ∈ pairs, d i ≤ a + c * ∑ j ∈ states, p j * sep (U j) (x i) (y i)) :
    (∑ i ∈ pairs, w i*d i) = a * (∑ i ∈ pairs, w i) + c*M ↔
      (∀ i ∈ pairs, 0 < w i →
        d i = a+c*(∑ j ∈ states, p j * sep (U j) (x i) (y i))) ∧
      (∀ j ∈ states, 0 < c * p j → (∑ i ∈ pairs, w i * sep (U j) (x i) (y i)) = M) := by
  let R (i : I) := a + c * ∑ j ∈ states, p j * sep (U j) (x i) (y i)
  let Z (j : A) := ∑ i ∈ pairs, w i * sep (U j) (x i) (y i)
  let r (i : I) := w i * (R i-d i)
  let z (j : A) := (c*p j) * (M-Z j)
  have rn : ∀ i ∈ pairs, 0 ≤ r i := fun i hi => mul_nonneg (hw i hi) (sub_nonneg.mpr (dom i hi))
  have zn : ∀ j ∈ states, 0 ≤ z j := fun j hj =>
    mul_nonneg (mul_nonneg hc (hp j hj)) (sub_nonneg.mpr (bound (U j)))
  have eq : a * (∑ i ∈ pairs, w i) + c*M - (∑ i ∈ pairs, w i*d i) =
      (∑ i ∈ pairs, r i) + (∑ j ∈ states, z j) :=
    weighted_defect pairs states x y w d U p a c M prob
  constructor
  · intro h
    have rr := Finset.sum_nonneg rn
    have zz := Finset.sum_nonneg zn
    have hr : ∑ i ∈ pairs, r i = 0 := by linarith only [h,eq,rr,zz]
    have hz : ∑ j ∈ states, z j = 0 := by linarith only [h,eq,rr,zz]
    constructor
    · intro i hi pos
      have zero : w i * (R i-d i) = 0 := (sum_eq_zero_iff_of_nonneg rn).mp hr i hi
      exact (sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left pos.ne')).symm
    · intro j hj pos
      have zero : (c*p j)*(M-Z j) = 0 := (sum_eq_zero_iff_of_nonneg zn).mp hz j hj
      exact (sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left pos.ne')).symm
  · rintro ⟨h1,h2⟩
    have hr : ∑ i ∈ pairs, r i = 0 := by
      refine sum_eq_zero fun i hi => ?_
      rcases (hw i hi).eq_or_lt with he|hlt
      · exact mul_eq_zero_of_left he.symm _
      · exact mul_eq_zero_of_right _ (sub_eq_zero.mpr (h1 i hi hlt).symm)
    have hz : ∑ j ∈ states, z j = 0 := by
      refine sum_eq_zero fun j hj => ?_
      rcases (mul_nonneg hc (hp j hj)).eq_or_lt with he|hlt
      · exact mul_eq_zero_of_left he.symm _
      · exact mul_eq_zero_of_right _ (sub_eq_zero.mpr (h2 j hj hlt).symm)
    linarith only [hr,hz,eq]

theorem mix_eq_iff (pairs : Finset I) (x y : I → V) (w d : I → ℝ)
    (P : Mix V) (a c M : ℝ)
    (hw : ∀ i ∈ pairs, 0 ≤ w i) (prob : P.mass = 1) (hc : 0 ≤ c)
    (bound : ∀ L : V → Bool, ∑ i ∈ pairs, w i * sep L (x i) (y i) ≤ M)
    (dom : ∀ i ∈ pairs, d i ≤ a + c * P.val (x i) (y i)) :
    (∑ i ∈ pairs, w i*d i) = a * (∑ i ∈ pairs, w i) + c*M ↔
      (∀ i ∈ pairs, 0 < w i → d i = a+c*P.val (x i) (y i)) ∧
      (∀ j : P.Ω, 0 < c * P.w j → (∑ i ∈ pairs, w i * sep (P.bit j) (x i) (y i)) = M) := by
  simpa only [Finset.mem_univ, true_implies, Mix.val] using
    weighted_eq_iff pairs univ x y w d P.bit P.w a c M hw (fun j _ => P.pos j) prob hc bound dom

open SimpleGraph Centers

/-- A single law works simultaneously for the equality criterion for all
    nonnegative demands. When the cover number is one the effective mass
    is zero, so the assertion correctly imposes no tightness on the cuts. -/
theorem graph_eq_iff [Finite V] [Nontrivial V] {G : SimpleGraph V} (conn : G.Connected) :
    ∃ P : Mix V, P.mass = 1 ∧
     (∀ x y, (G.dist x y : ℝ) ≤ 3+3*((coverMin G-1:ℕ):ℝ)*P.val x y) ∧
     ∀ (I : Type v) (pairs : Finset I) (x y : I → V) (w : I → ℝ) (M : ℝ),
       (∀ i ∈ pairs, 0 ≤ w i) →
       (∀ f : V → Bool, ∑ i ∈ pairs, w i * sep f (x i) (y i) ≤ M) →
       ((∑ i ∈ pairs, w i * (G.dist (x i) (y i) : ℝ)) =
         3*(∑ i ∈ pairs, w i)+3*((coverMin G-1:ℕ):ℝ)*M ↔
        (∀ i ∈ pairs, 0 < w i →
         (G.dist (x i) (y i):ℝ) = 3+3*((coverMin G-1:ℕ):ℝ)*P.val (x i) (y i)) ∧
        (∀ j : P.Ω, 0 < 3*((coverMin G-1:ℕ):ℝ) * P.w j →
           (∑ i ∈ pairs, w i * sep (P.bit j) (x i) (y i)) = M)) := by
  obtain ⟨P,hm,hd⟩ := random_cut conn
  refine ⟨P,hm,hd,?_⟩
  intro I pairs x y w M hw bound
  exact mix_eq_iff pairs x y w (fun i => (G.dist (x i) (y i):ℝ)) P 3
    (3*((coverMin G-1:ℕ):ℝ)) M hw hm
    (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) bound (fun i _ => hd (x i) (y i))

#print axioms graph_eq_iff
#print axioms weighted_defect
#print axioms weighted_eq_iff
#print axioms mix_eq_iff
end
end Terminals.STBudget
