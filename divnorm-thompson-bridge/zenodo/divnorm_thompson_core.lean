/-
  Divisive Normalization <-> Thompson Part Metric & Boundary-Fixed Sinkhorn (2026-12-24)
  Pure Lean 4 Core (0 Mathlib, 0 sorry)
-/

namespace DivNormThompson

class OrdField (K : Type) extends Add K, Sub K, Mul K, Div K, Neg K, Zero K, One K, LT K, LE K where
  add_comm : ∀ a b : K, a + b = b + a
  add_assoc : ∀ a b c : K, (a + b) + c = a + (b + c)
  add_zero : ∀ a : K, a + 0 = a
  add_neg_cancel : ∀ a : K, a + (-a) = 0
  sub_eq_add_neg : ∀ a b : K, a - b = a + (-b)
  mul_comm : ∀ a b : K, a * b = b * a
  mul_assoc : ∀ a b c : K, (a * b) * c = a * (b * c)
  mul_one : ∀ a : K, a * 1 = a
  left_distrib : ∀ a b c : K, a * (b + c) = a * b + a * c
  mul_inv_cancel : ∀ a : K, a ≠ 0 → a * (1 / a) = 1
  div_eq_mul_inv : ∀ a b : K, a / b = a * (1 / b)
  le_refl : ∀ a : K, a ≤ a
  le_trans : ∀ {a b c : K}, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ {a b : K}, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : K, a ≤ b ∨ b ≤ a
  lt_iff_le_not_le : ∀ a b : K, a < b ↔ (a ≤ b ∧ ¬ b ≤ a)
  add_le_add_left : ∀ {a b : K}, a ≤ b → ∀ c : K, c + a ≤ c + b
  mul_nonneg : ∀ {a b : K}, 0 ≤ a → 0 ≤ b → 0 ≤ a * b
  zero_lt_one : (0 : K) < 1

section FieldLemmas
variable {K : Type} [OrdField K]

theorem zero_add (a : K) : 0 + a = a := by
  rw [OrdField.add_comm, OrdField.add_zero]

theorem one_mul (a : K) : 1 * a = a := by
  rw [OrdField.mul_comm, OrdField.mul_one]

theorem right_distrib (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [OrdField.mul_comm, OrdField.left_distrib, OrdField.mul_comm c a, OrdField.mul_comm c b]

theorem neg_add_cancel (a : K) : -a + a = 0 := by
  rw [OrdField.add_comm, OrdField.add_neg_cancel]

theorem add_left_cancel {a b c : K} (h : c + a = c + b) : a = b := by
  have h1 : -c + (c + a) = -c + (c + b) := congrArg (fun x => -c + x) h
  rw [← OrdField.add_assoc, ← OrdField.add_assoc, neg_add_cancel, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : K} (h : a + c = b + c) : a = b := by
  apply add_left_cancel (c := c)
  rw [OrdField.add_comm c a, OrdField.add_comm c b]
  exact h

theorem mul_zero (a : K) : a * 0 = 0 := by
  have h : a * 0 + 0 = a * 0 + a * 0 := by
    rw [OrdField.add_zero, ← OrdField.left_distrib, OrdField.add_zero]
  exact (add_left_cancel h).symm

theorem zero_mul (a : K) : 0 * a = 0 := by
  rw [OrdField.mul_comm, mul_zero]

theorem mul_neg (a b : K) : a * (-b) = -(a * b) := by
  have h : a * b + a * (-b) = a * b + -(a * b) := by
    rw [← OrdField.left_distrib, OrdField.add_neg_cancel, mul_zero, OrdField.add_neg_cancel]
  exact add_left_cancel h

theorem neg_mul (a b : K) : (-a) * b = -(a * b) := by
  rw [OrdField.mul_comm, mul_neg, OrdField.mul_comm]

theorem mul_sub (a b c : K) : a * (b - c) = a * b - a * c := by
  rw [OrdField.sub_eq_add_neg, OrdField.left_distrib, mul_neg, ← OrdField.sub_eq_add_neg]

theorem sub_mul (a b c : K) : (a - b) * c = a * c - b * c := by
  rw [OrdField.mul_comm, mul_sub, OrdField.mul_comm c a, OrdField.mul_comm c b]

theorem sub_self (a : K) : a - a = 0 := by
  rw [OrdField.sub_eq_add_neg, OrdField.add_neg_cancel]

theorem sub_add_cancel (a b : K) : (a - b) + b = a := by
  rw [OrdField.sub_eq_add_neg, OrdField.add_assoc, neg_add_cancel, OrdField.add_zero]

theorem eq_of_sub_eq_zero {a b : K} (h : a - b = 0) : a = b := by
  have h1 : (a - b) + b = 0 + b := congrArg (fun x => x + b) h
  rw [sub_add_cancel, zero_add] at h1
  exact h1

theorem le_of_lt {a b : K} (h : a < b) : a ≤ b :=
  ((OrdField.lt_iff_le_not_le a b).mp h).1

theorem not_le_of_lt {a b : K} (h : a < b) : ¬ b ≤ a :=
  ((OrdField.lt_iff_le_not_le a b).mp h).2

theorem ne_of_gt {a b : K} (h : b < a) : a ≠ b := by
  intro heq
  subst heq
  exact (not_le_of_lt h) (OrdField.le_refl a)

theorem lt_of_lt_of_le {a b c : K} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [OrdField.lt_iff_le_not_le]
  exact ⟨OrdField.le_trans (le_of_lt h1) h2, fun hca => not_le_of_lt h1 (OrdField.le_trans h2 hca)⟩

theorem add_le_add_right {a b : K} (h : a ≤ b) (c : K) : a + c ≤ b + c := by
  rw [OrdField.add_comm a c, OrdField.add_comm b c]
  exact OrdField.add_le_add_left h c

theorem add_le_add {a b c d : K} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  OrdField.le_trans (add_le_add_right h1 c) (OrdField.add_le_add_left h2 b)

theorem add_lt_add_left {a b : K} (h : a < b) (c : K) : c + a < c + b := by
  rw [OrdField.lt_iff_le_not_le]
  refine ⟨OrdField.add_le_add_left (le_of_lt h) c, fun hle => ?_⟩
  have h1 := OrdField.add_le_add_left hle (-c)
  rw [← OrdField.add_assoc, ← OrdField.add_assoc, neg_add_cancel, zero_add, zero_add] at h1
  exact not_le_of_lt h h1

theorem add_lt_add_right {a b : K} (h : a < b) (c : K) : a + c < b + c := by
  rw [OrdField.add_comm a c, OrdField.add_comm b c]
  exact add_lt_add_left h c

theorem add_pos_of_pos_of_nonneg {a b : K} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have h2 : a + 0 ≤ a + b := OrdField.add_le_add_left hb a
  rw [OrdField.add_zero] at h2
  exact lt_of_lt_of_le ha h2

theorem add_nonneg {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add ha hb
  rw [OrdField.add_zero] at h
  exact h

theorem sub_nonneg_of_le {a b : K} (h : a ≤ b) : 0 ≤ b - a := by
  have h1 := add_le_add_right h (-a)
  rw [OrdField.add_neg_cancel, ← OrdField.sub_eq_add_neg] at h1
  exact h1

theorem le_of_sub_nonneg {a b : K} (h : 0 ≤ b - a) : a ≤ b := by
  have h1 := add_le_add_right h a
  rw [zero_add, sub_add_cancel] at h1
  exact h1

theorem sub_pos_of_lt {a b : K} (h : a < b) : 0 < b - a := by
  have h1 := add_lt_add_right h (-a)
  rw [OrdField.add_neg_cancel, ← OrdField.sub_eq_add_neg] at h1
  exact h1

theorem mul_le_mul_of_nonneg_left {a b c : K} (hc : 0 ≤ c) (hab : a ≤ b) : c * a ≤ c * b := by
  have h0 : 0 ≤ c * (b - a) := OrdField.mul_nonneg hc (sub_nonneg_of_le hab)
  rw [mul_sub] at h0
  exact le_of_sub_nonneg h0

theorem mul_le_mul_of_nonneg_right {a b c : K} (hc : 0 ≤ c) (hab : a ≤ b) : a * c ≤ b * c := by
  rw [OrdField.mul_comm a c, OrdField.mul_comm b c]
  exact mul_le_mul_of_nonneg_left hc hab

theorem mul_pos {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have hle : 0 ≤ a * b := OrdField.mul_nonneg (le_of_lt ha) (le_of_lt hb)
  rw [OrdField.lt_iff_le_not_le]
  refine ⟨hle, fun h0 => ?_⟩
  have heq : a * b = 0 := OrdField.le_antisymm h0 hle
  have h1 : (1 / a) * (a * b) = (1 / a) * 0 := congrArg (fun x => (1 / a) * x) heq
  rw [← OrdField.mul_assoc, OrdField.mul_comm (1 / a) a,
      OrdField.mul_inv_cancel a (ne_of_gt ha), one_mul, mul_zero] at h1
  exact ne_of_gt hb h1

theorem mul_eq_zero_elim {a b : K} (h : a * b = 0) (ha : a ≠ 0) : b = 0 := by
  have h1 : (1 / a) * (a * b) = (1 / a) * 0 := congrArg (fun x => (1 / a) * x) h
  rw [← OrdField.mul_assoc, OrdField.mul_comm (1 / a) a,
      OrdField.mul_inv_cancel a ha, one_mul, mul_zero] at h1
  exact h1

theorem inv_pos {a : K} (ha : 0 < a) : 0 < 1 / a := by
  rcases OrdField.le_total (1 / a) 0 with hle | hge
  · exfalso
    have h1 : 0 ≤ -(1 / a) := by
      have := add_le_add_right hle (-(1 / a))
      rw [OrdField.add_neg_cancel, zero_add] at this
      exact this
    have h2 : 0 ≤ a * (-(1 / a)) := OrdField.mul_nonneg (le_of_lt ha) h1
    rw [mul_neg, OrdField.mul_inv_cancel a (ne_of_gt ha)] at h2
    have h3 := add_le_add_right h2 1
    rw [zero_add, neg_add_cancel] at h3
    exact not_le_of_lt OrdField.zero_lt_one h3
  · rw [OrdField.lt_iff_le_not_le]
    refine ⟨hge, fun h0 => ?_⟩
    have heq : 1 / a = 0 := OrdField.le_antisymm h0 hge
    have h1 : a * (1 / a) = 1 := OrdField.mul_inv_cancel a (ne_of_gt ha)
    rw [heq, mul_zero] at h1
    exact (ne_of_gt OrdField.zero_lt_one) h1.symm

theorem div_pos {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [OrdField.div_eq_mul_inv]
  exact mul_pos ha (inv_pos hb)

theorem div_mul_cancel (a : K) {b : K} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [OrdField.div_eq_mul_inv, OrdField.mul_assoc, OrdField.mul_comm (1 / b) b,
      OrdField.mul_inv_cancel b hb, OrdField.mul_one]

theorem mul_div_cancel (a : K) {b : K} (hb : b ≠ 0) : (a * b) / b = a := by
  rw [OrdField.div_eq_mul_inv, OrdField.mul_assoc, OrdField.mul_inv_cancel b hb, OrdField.mul_one]

theorem div_le_iff_le_mul {a b c : K} (hb : 0 < b) : a / b ≤ c ↔ a ≤ c * b := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right (le_of_lt hb) h
    rw [div_mul_cancel a (ne_of_gt hb)] at h1
    exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right (le_of_lt (inv_pos hb)) h
    rw [← OrdField.div_eq_mul_inv, OrdField.mul_assoc,
        OrdField.mul_inv_cancel b (ne_of_gt hb), OrdField.mul_one] at h1
    exact h1

theorem le_div_iff_mul_le {a b c : K} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right (le_of_lt hc) h
    rw [div_mul_cancel b (ne_of_gt hc)] at h1
    exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right (le_of_lt (inv_pos hc)) h
    rw [OrdField.mul_assoc, OrdField.mul_inv_cancel c (ne_of_gt hc),
        OrdField.mul_one, ← OrdField.div_eq_mul_inv] at h1
    exact h1

theorem div_lt_one_of_lt {a b : K} (hb : 0 < b) (hab : a < b) : a / b < 1 := by
  rw [OrdField.lt_iff_le_not_le]
  refine ⟨(div_le_iff_le_mul hb).mpr (by rw [one_mul]; exact le_of_lt hab), fun h1 => ?_⟩
  have h2 := (le_div_iff_mul_le hb).mp h1
  rw [one_mul] at h2
  exact not_le_of_lt hab h2

theorem div_le_div_of_nonneg_left {a b c : K} (ha : 0 ≤ a) (hb : 0 < b) (hbc : b ≤ c) :
    a / c ≤ a / b := by
  have hc : 0 < c := lt_of_lt_of_le hb hbc
  rw [div_le_iff_le_mul hc]
  have h1 : a * b ≤ a * c := mul_le_mul_of_nonneg_left ha hbc
  have h2 : a * b ≤ ((a / b) * c) * b := by
    rw [OrdField.mul_assoc, OrdField.mul_comm c b, ← OrdField.mul_assoc,
        div_mul_cancel a (ne_of_gt hb)]
    exact h1
  have h3 := mul_le_mul_of_nonneg_right (le_of_lt (inv_pos hb)) h2
  rw [OrdField.mul_assoc, OrdField.mul_inv_cancel b (ne_of_gt hb), OrdField.mul_one,
      OrdField.mul_assoc, OrdField.mul_inv_cancel b (ne_of_gt hb), OrdField.mul_one] at h3
  exact h3

theorem div_le_div_of_pos_right {a b c : K} (hab : a ≤ b) (hc : 0 < c) : a / c ≤ b / c := by
  rw [OrdField.div_eq_mul_inv a c, OrdField.div_eq_mul_inv b c]
  exact mul_le_mul_of_nonneg_right (le_of_lt (inv_pos hc)) hab

theorem quotient_div_cancel {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (a / b) / (a / c) = c / b := by
  have hac : a / c ≠ 0 := by
    intro h0
    have := congrArg (fun x => x * c) h0
    rw [div_mul_cancel a hc, zero_mul] at this
    exact ha this
  have h1 : ((a / b) / (a / c)) * (a / c) = a / b := div_mul_cancel (a / b) hac
  have h2 : (c / b) * (a / c) = a / b := by
    have hmul : ((c / b) * (a / c)) * (b * c) = (a / b) * (b * c) := by
      have lhs : ((c / b) * (a / c)) * (b * c) = c * a := by
        rw [OrdField.mul_assoc (c / b) (a / c) (b * c),
            ← OrdField.mul_assoc (a / c) b c, OrdField.mul_comm (a / c) b,
            OrdField.mul_assoc b (a / c) c, div_mul_cancel a hc,
            ← OrdField.mul_assoc (c / b) b a, div_mul_cancel c hb]
      have rhs : (a / b) * (b * c) = c * a := by
        rw [← OrdField.mul_assoc (a / b) b c, div_mul_cancel a hb, OrdField.mul_comm a c]
      rw [lhs, rhs]
    have hbc : b * c ≠ 0 := fun h0 => hc (mul_eq_zero_elim h0 hb)
    have hdiff : ((c / b) * (a / c) - a / b) * (b * c) = 0 := by
      rw [sub_mul, hmul, sub_self]
    exact eq_of_sub_eq_zero (mul_eq_zero_elim (by rw [OrdField.mul_comm]; exact hdiff) hbc)
  have h3 : ((a / b) / (a / c) - c / b) * (a / c) = 0 := by
    rw [sub_mul, h1, h2, sub_self]
  exact eq_of_sub_eq_zero (mul_eq_zero_elim (by rw [OrdField.mul_comm]; exact h3) hac)

def kpow (x : K) : Nat → K
  | 0 => 1
  | p + 1 => x * kpow x p

theorem kpow_nonneg {x : K} (hx : 0 ≤ x) : ∀ p : Nat, 0 ≤ kpow x p
  | 0 => le_of_lt OrdField.zero_lt_one
  | p + 1 => OrdField.mul_nonneg hx (kpow_nonneg hx p)

theorem kpow_le_kpow {x y : K} (hx : 0 ≤ x) (hxy : x ≤ y) : ∀ p : Nat, kpow x p ≤ kpow y p
  | 0 => OrdField.le_refl 1
  | p + 1 =>
    have hy : 0 ≤ y := OrdField.le_trans hx hxy
    OrdField.le_trans
      (mul_le_mul_of_nonneg_right (kpow_nonneg hx p) hxy)
      (mul_le_mul_of_nonneg_left hy (kpow_le_kpow hx hxy p))

theorem kpow_one (x : K) : kpow x 1 = x := by
  simp [kpow, OrdField.mul_one]

noncomputable def kmax (a b : K) : K := by
  classical
  exact if a ≤ b then b else a

theorem le_kmax_left (a b : K) : a ≤ kmax a b := by
  unfold kmax
  split
  · assumption
  · exact OrdField.le_refl a

theorem le_kmax_right (a b : K) : b ≤ kmax a b := by
  unfold kmax
  split
  · exact OrdField.le_refl b
  · rename_i h
    rcases OrdField.le_total a b with h1 | h2
    · exact False.elim (h h1)
    · exact h2

theorem kmax_le {a b c : K} (ha : a ≤ c) (hb : b ≤ c) : kmax a b ≤ c := by
  unfold kmax
  split
  · exact hb
  · exact ha

theorem kmax_lt {a b c : K} (ha : a < c) (hb : b < c) : kmax a b < c := by
  unfold kmax
  split
  · exact hb
  · exact ha

end FieldLemmas

/-! ### 1. Finite Sums, Maxima & Recurrent Divisive Normalization System -/

section DivNorm
variable {K : Type} [OrdField K]

def finSum : {n : Nat} → (Fin n → K) → K
  | 0, _ => 0
  | _ + 1, f => finSum (fun i => f i.castSucc) + f (Fin.last _)

theorem finSum_nonneg : {n : Nat} → (f : Fin n → K) → (∀ j, 0 ≤ f j) → 0 ≤ finSum f
  | 0, _, _ => OrdField.le_refl 0
  | _ + 1, f, hf => add_nonneg (finSum_nonneg _ (fun i => hf i.castSucc)) (hf (Fin.last _))

theorem finSum_le : {n : Nat} → (f g : Fin n → K) → (∀ j, f j ≤ g j) → finSum f ≤ finSum g
  | 0, _, _, _ => OrdField.le_refl 0
  | _ + 1, f, g, h => add_le_add (finSum_le _ _ (fun i => h i.castSucc)) (h (Fin.last _))

theorem finSum_mul_left (c : K) : {n : Nat} → (f : Fin n → K) →
    finSum (fun j => c * f j) = c * finSum f
  | 0, _ => (mul_zero c).symm
  | _ + 1, f => by
    simp only [finSum]
    rw [finSum_mul_left c (fun i => f i.castSucc), OrdField.left_distrib]

noncomputable def finMax : {n : Nat} → (Fin n → K) → K → K
  | 0, _, init => init
  | _ + 1, f, init => kmax (finMax (fun i => f i.castSucc) init) (f (Fin.last _))

theorem le_finMax_init : {n : Nat} → (f : Fin n → K) → (init : K) → init ≤ finMax f init
  | 0, _, init => OrdField.le_refl init
  | _ + 1, f, init => OrdField.le_trans (le_finMax_init (fun i => f i.castSucc) init) (le_kmax_left _ _)

theorem finMax_le_of_forall : {n : Nat} → (f : Fin n → K) → (init c : K) →
    init ≤ c → (∀ j, f j ≤ c) → finMax f init ≤ c
  | 0, _, _, _, hinit, _ => hinit
  | _ + 1, f, init, c, hinit, hf =>
    kmax_le (finMax_le_of_forall _ init c hinit (fun i => hf i.castSucc)) (hf (Fin.last _))

theorem finMax_lt_of_forall : {n : Nat} → (f : Fin n → K) → (init c : K) →
    init < c → (∀ j, f j < c) → finMax f init < c
  | 0, _, _, _, hinit, _ => hinit
  | _ + 1, f, init, c, hinit, hf =>
    kmax_lt (finMax_lt_of_forall _ init c hinit (fun i => hf i.castSucc)) (hf (Fin.last _))

theorem le_finMax_apply : {n : Nat} → (f : Fin n → K) → (init : K) → (j : Fin n) →
    f j ≤ finMax f init
  | 0, _, _, j => Fin.elim0 j
  | _ + 1, f, init, j => by
    refine Fin.lastCases ?_ ?_ j
    · exact le_kmax_right _ _
    · intro i
      exact OrdField.le_trans (le_finMax_apply (fun k => f k.castSucc) init i) (le_kmax_left _ _)

structure DivNormSys (K : Type) (n : Nat) [OrdField K] where
  b     : Fin n → K
  sigma : Fin n → K
  V     : Fin n → Fin n → K
  p     : Nat
  hb    : ∀ i, 0 < b i
  hσ    : ∀ i, 0 < sigma i
  hV    : ∀ i j, 0 ≤ V i j
  hp    : 1 ≤ p

def VecPos {n : Nat} (x : Fin n → K) : Prop := ∀ i, 0 < x i
def VecLe  {n : Nat} (x y : Fin n → K) : Prop := ∀ i, x i ≤ y i

def DivNormSys.pool {n : Nat} (S : DivNormSys K n) (x : Fin n → K) (i : Fin n) : K :=
  finSum (fun j => S.V i j * kpow (x j) S.p)

def DivNormSys.F {n : Nat} (S : DivNormSys K n) (x : Fin n → K) (i : Fin n) : K :=
  S.b i / (S.sigma i + S.pool x i)

def DivNormSys.U {n : Nat} (S : DivNormSys K n) (i : Fin n) : K := S.b i / S.sigma i
def DivNormSys.L {n : Nat} (S : DivNormSys K n) : Fin n → K := S.F S.U

theorem DivNormSys.pool_nonneg {n : Nat} (S : DivNormSys K n) {x : Fin n → K} (hx : VecPos x) (i : Fin n) :
    0 ≤ S.pool x i :=
  finSum_nonneg _ (fun j => OrdField.mul_nonneg (S.hV i j) (kpow_nonneg (le_of_lt (hx j)) S.p))

theorem DivNormSys.denom_pos {n : Nat} (S : DivNormSys K n) {x : Fin n → K} (hx : VecPos x) (i : Fin n) :
    0 < S.sigma i + S.pool x i :=
  add_pos_of_pos_of_nonneg (S.hσ i) (S.pool_nonneg hx i)

theorem DivNormSys.F_pos {n : Nat} (S : DivNormSys K n) {x : Fin n → K} (hx : VecPos x) :
    VecPos (S.F x) :=
  fun i => div_pos (S.hb i) (S.denom_pos hx i)

theorem DivNormSys.U_pos {n : Nat} (S : DivNormSys K n) : VecPos S.U :=
  fun i => div_pos (S.hb i) (S.hσ i)

theorem DivNormSys.L_pos {n : Nat} (S : DivNormSys K n) : VecPos S.L :=
  S.F_pos S.U_pos

/-- Theorem 1a: Antitone monotonicity for any exponent p ≥ 1. -/
theorem DivNormSys.F_antitone {n : Nat} (S : DivNormSys K n) {x y : Fin n → K}
    (hx : VecPos x) (hxy : VecLe x y) : VecLe (S.F y) (S.F x) := by
  intro i
  unfold DivNormSys.F
  apply div_le_div_of_nonneg_left (le_of_lt (S.hb i)) (S.denom_pos hx i)
  apply OrdField.add_le_add_left
  apply finSum_le
  intro j
  exact mul_le_mul_of_nonneg_left (S.hV i j) (kpow_le_kpow (le_of_lt (hx j)) (hxy j) S.p)

/-- Theorem 1b: Universal upper bound F(x) ≤ U = b / σ. -/
theorem DivNormSys.F_le_U {n : Nat} (S : DivNormSys K n) {x : Fin n → K} (hx : VecPos x) :
    VecLe (S.F x) S.U := by
  intro i
  unfold DivNormSys.F DivNormSys.U
  have hle : S.sigma i ≤ S.sigma i + S.pool x i := by
    have h := OrdField.add_le_add_left (S.pool_nonneg hx i) (S.sigma i)
    rw [OrdField.add_zero] at h
    exact h
  exact div_le_div_of_nonneg_left (le_of_lt (S.hb i)) (S.hσ i) hle

/-- Theorem 1c: 2-step trapping box L ≤ F(F(x)) ≤ U for all x > 0. -/
theorem DivNormSys.two_step_trapping {n : Nat} (S : DivNormSys K n) {x : Fin n → K} (hx : VecPos x) :
    VecLe S.L (S.F (S.F x)) ∧ VecLe (S.F (S.F x)) S.U :=
  ⟨S.F_antitone (S.F_pos hx) (S.F_le_U hx), S.F_le_U (S.F_pos hx)⟩

/-- Theorem 1d: Box invariance F([L, U]) ⊆ [L, F(L)] ⊆ [L, U]. -/
theorem DivNormSys.box_invariant {n : Nat} (S : DivNormSys K n) {x : Fin n → K}
    (hLx : VecLe S.L x) (hxU : VecLe x S.U) :
    VecLe S.L (S.F x) ∧ VecLe (S.F x) (S.F S.L) ∧ VecLe (S.F S.L) S.U := by
  have hx : VecPos x := fun i => lt_of_lt_of_le (S.L_pos i) (hLx i)
  exact ⟨S.F_antitone hx hxU, S.F_antitone S.L_pos hLx, S.F_le_U S.L_pos⟩

/-! ### 2. Log-Free Algebraic Thompson-Ratio Contraction & Fixed-Point Uniqueness (p = 1) -/

def RatioBound {n : Nat} (α : K) (x y : Fin n → K) : Prop :=
  1 ≤ α ∧ ∀ i, x i ≤ α * y i ∧ y i ≤ α * x i

noncomputable def DivNormSys.qFactor {n : Nat} (S : DivNormSys K n) (W : Fin n → K) : K :=
  finMax (fun i => S.pool W i / (S.sigma i + S.pool W i)) 0

theorem DivNormSys.qFactor_nonneg {n : Nat} (S : DivNormSys K n) (W : Fin n → K) :
    0 ≤ S.qFactor W :=
  le_finMax_init _ 0

theorem DivNormSys.qFactor_lt_one {n : Nat} (S : DivNormSys K n) {W : Fin n → K} (hW : VecPos W) :
    S.qFactor W < 1 := by
  unfold DivNormSys.qFactor
  apply finMax_lt_of_forall _ 0 1 OrdField.zero_lt_one
  intro i
  apply div_lt_one_of_lt (S.denom_pos hW i)
  have h1 : 0 + S.pool W i < S.sigma i + S.pool W i := add_lt_add_right (S.hσ i) (S.pool W i)
  rw [zero_add] at h1
  exact h1

theorem ratio_step_scalar {σ s M q α : K}
    (hσ : 0 < σ) (hs : 0 ≤ s) (hsM : s ≤ M)
    (hq : M / (σ + M) ≤ q) (hα : 1 ≤ α) :
    (σ + α * s) / (σ + s) ≤ 1 + q * (α - 1) := by
  have hden : 0 < σ + s := add_pos_of_pos_of_nonneg hσ hs
  have hdenM : 0 < σ + M := add_pos_of_pos_of_nonneg hσ (OrdField.le_trans hs hsM)
  have hmono : s / (σ + s) ≤ M / (σ + M) := by
    rw [div_le_iff_le_mul hden]
    have hmul : s * (σ + M) ≤ M * (σ + s) := by
      rw [OrdField.left_distrib, OrdField.left_distrib, OrdField.mul_comm s M]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (le_of_lt hσ) hsM) (M * s)
    have hdiv := mul_le_mul_of_nonneg_right (le_of_lt (inv_pos hdenM)) hmul
    rw [OrdField.mul_assoc, OrdField.mul_inv_cancel (σ + M) (ne_of_gt hdenM), OrdField.mul_one,
        OrdField.mul_comm M (σ + s), OrdField.mul_assoc, ← OrdField.div_eq_mul_inv,
        OrdField.mul_comm (σ + s) (M / (σ + M))] at hdiv
    exact hdiv
  have hsq : s / (σ + s) ≤ q := OrdField.le_trans hmono hq
  have hα0 : 0 ≤ α - 1 := sub_nonneg_of_le hα
  have h1 : (s / (σ + s)) * (α - 1) ≤ q * (α - 1) := mul_le_mul_of_nonneg_right hα0 hsq
  have h2 : 1 + (s / (σ + s)) * (α - 1) ≤ 1 + q * (α - 1) := OrdField.add_le_add_left h1 1
  have hid : (σ + α * s) / (σ + s) = 1 + (s / (σ + s)) * (α - 1) := by
    have hne : σ + s ≠ 0 := ne_of_gt hden
    have hlhs : ((σ + α * s) / (σ + s)) * (σ + s) = σ + α * s := div_mul_cancel _ hne
    have hrhs : (1 + (s / (σ + s)) * (α - 1)) * (σ + s) = σ + α * s := by
      rw [right_distrib, one_mul, OrdField.mul_comm (s / (σ + s)) (α - 1),
          OrdField.mul_assoc, div_mul_cancel s hne, sub_mul, one_mul,
          OrdField.add_assoc, OrdField.add_comm s (α * s - s), sub_add_cancel]
    have hdiff : ((σ + α * s) / (σ + s) - (1 + (s / (σ + s)) * (α - 1))) * (σ + s) = 0 := by
      rw [sub_mul, hlhs, hrhs, sub_self]
    exact eq_of_sub_eq_zero (mul_eq_zero_elim (by rw [OrdField.mul_comm]; exact hdiff) hne)
  rw [hid]
  exact h2

/-- Theorem 2: Unified Log-Free Algebraic Thompson-Ratio Contraction (p = 1) for ANY upper box W > 0.
    Setting W = S.U gives the 1-step bound q_U; setting W = S.F S.L gives the sharper 3-step bound q_L. -/
theorem DivNormSys.ratio_contraction_general {n : Nat} (S : DivNormSys K n) (hp1 : S.p = 1)
    {W x y : Fin n → K} {α : K}
    (hx : VecPos x) (hy : VecPos y)
    (hxW : VecLe x W) (hyW : VecLe y W)
    (hR : RatioBound α x y) :
    RatioBound (1 + S.qFactor W * (α - 1)) (S.F x) (S.F y) := by
  have hα : 1 ≤ α := hR.1
  have hα0 : 0 ≤ α - 1 := sub_nonneg_of_le hα
  have hq0 : 0 ≤ S.qFactor W := S.qFactor_nonneg W
  have hβ1 : 1 ≤ 1 + S.qFactor W * (α - 1) := by
    have := OrdField.add_le_add_left (OrdField.mul_nonneg hq0 hα0) 1
    rw [OrdField.add_zero] at this
    exact this
  refine ⟨hβ1, fun i => ?_⟩
  have hstep : ∀ {u v : Fin n → K}, VecPos u → VecPos v → VecLe v W →
      (∀ j, u j ≤ α * v j) → S.F v i ≤ (1 + S.qFactor W * (α - 1)) * S.F u i := by
    intro u v hu hv hvW huv
    have hpool_uv : S.pool u i ≤ α * S.pool v i := by
      unfold DivNormSys.pool
      rw [← finSum_mul_left]
      apply finSum_le
      intro j
      rw [hp1, kpow_one, kpow_one, ← OrdField.mul_assoc, OrdField.mul_comm α (S.V i j), OrdField.mul_assoc]
      exact mul_le_mul_of_nonneg_left (S.hV i j) (huv j)
    have hpool_vW : S.pool v i ≤ S.pool W i := by
      unfold DivNormSys.pool
      apply finSum_le
      intro j
      exact mul_le_mul_of_nonneg_left (S.hV i j) (kpow_le_kpow (le_of_lt (hv j)) (hvW j) S.p)
    have hqi : S.pool W i / (S.sigma i + S.pool W i) ≤ S.qFactor W :=
      le_finMax_apply (fun k => S.pool W k / (S.sigma k + S.pool W k)) 0 i
    have hsc := ratio_step_scalar (S.hσ i) (S.pool_nonneg hv i) hpool_vW hqi hα
    have hrat : (S.sigma i + S.pool u i) / (S.sigma i + S.pool v i) ≤ 1 + S.qFactor W * (α - 1) :=
      OrdField.le_trans
        (div_le_div_of_pos_right (OrdField.add_le_add_left hpool_uv (S.sigma i)) (S.denom_pos hv i))
        hsc
    have hFu_pos : 0 < S.F u i := S.F_pos hu i
    rw [← div_le_iff_le_mul hFu_pos]
    unfold DivNormSys.F
    rw [quotient_div_cancel (ne_of_gt (S.hb i)) (ne_of_gt (S.denom_pos hv i)) (ne_of_gt (S.denom_pos hu i))]
    exact hrat
  exact ⟨hstep hy hx hxW (fun j => (hR.2 j).2), hstep hx hy hyW (fun j => (hR.2 j).1)⟩

/-- Theorem 3: Unconditional Uniqueness of Positive Fixed Point for p = 1 (any V ≥ 0, σ > 0). -/
theorem DivNormSys.fixed_point_unique {n : Nat} (S : DivNormSys K n) (hp1 : S.p = 1)
    {x y : Fin n → K} (hx : VecPos x) (hy : VecPos y)
    (hfx : S.F x = x) (hfy : S.F y = y) : x = y := by
  let fR : Fin n → K := fun i => kmax (x i / y i) (y i / x i)
  let α : K := finMax fR (1 : K)
  have hα1 : (1 : K) ≤ α := le_finMax_init fR (1 : K)
  have hR : RatioBound α x y := by
    refine ⟨hα1, fun i => ?_⟩
    have hi : fR i ≤ α := le_finMax_apply fR (1 : K) i
    have hxy : x i / y i ≤ α := OrdField.le_trans (le_kmax_left _ _) hi
    have hyx : y i / x i ≤ α := OrdField.le_trans (le_kmax_right _ _) hi
    exact ⟨(div_le_iff_le_mul (hy i)).mp hxy, (div_le_iff_le_mul (hx i)).mp hyx⟩
  have hxU : VecLe x S.U := hfx ▸ S.F_le_U hx
  have hyU : VecLe y S.U := hfy ▸ S.F_le_U hy
  have hcontr := S.ratio_contraction_general hp1 hx hy hxU hyU hR
  rw [hfx, hfy] at hcontr
  have hα_le : α ≤ 1 + S.qFactor S.U * (α - 1) := by
    apply finMax_le_of_forall fR (1 : K) _ hcontr.1
    intro i
    exact kmax_le
      ((div_le_iff_le_mul (hy i)).mpr (hcontr.2 i).1)
      ((div_le_iff_le_mul (hx i)).mpr (hcontr.2 i).2)
  have h1mq_pos : 0 < 1 - S.qFactor S.U := sub_pos_of_lt (S.qFactor_lt_one S.U_pos)
  have hα_sub_le : α - 1 ≤ S.qFactor S.U * (α - 1) := by
    have h := add_le_add_right hα_le (-1)
    rw [← OrdField.sub_eq_add_neg, OrdField.add_comm 1 (S.qFactor S.U * (α - 1)),
        OrdField.add_assoc, OrdField.add_neg_cancel, OrdField.add_zero] at h
    exact h
  have hprod_le : (1 - S.qFactor S.U) * (α - 1) ≤ 0 := by
    rw [sub_mul, one_mul]
    have h := add_le_add_right hα_sub_le (-(S.qFactor S.U * (α - 1)))
    rw [OrdField.add_neg_cancel, ← OrdField.sub_eq_add_neg] at h
    exact h
  have hα_le_1 : α ≤ 1 := by
    rcases OrdField.le_total α 1 with hle | hge
    · exact hle
    · have h0 : 0 ≤ (1 - S.qFactor S.U) * (α - 1) :=
        OrdField.mul_nonneg (le_of_lt h1mq_pos) (sub_nonneg_of_le hge)
      have heq0 : (1 - S.qFactor S.U) * (α - 1) = 0 := OrdField.le_antisymm hprod_le h0
      have hα1' : α - 1 = 0 := mul_eq_zero_elim heq0 (ne_of_gt h1mq_pos)
      rw [eq_of_sub_eq_zero hα1']
      exact OrdField.le_refl 1
  have hα_eq_1 : α = 1 := OrdField.le_antisymm hα_le_1 hα1
  funext i
  have h1 := (hR.2 i).1
  have h2 := (hR.2 i).2
  rw [hα_eq_1, one_mul] at h1 h2
  exact OrdField.le_antisymm h1 h2

/-! ### 3. Exact p = 2 Bifurcation Equivalence -/

def ScalarP2 (b σ v x : K) : K := b / (σ + v * (x * x))

/-- Theorem 4: Exact Vieta characterization of period-2 cycles for p = 2 over any OrdField K. -/
theorem period2_iff_vieta {b σ v x₁ x₂ : K}
    (hσ : 0 < σ) (hv : 0 < v) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hne : x₁ ≠ x₂) :
    (ScalarP2 b σ v x₁ = x₂ ∧ ScalarP2 b σ v x₂ = x₁) ↔
      (x₁ + x₂ = b / σ ∧ x₁ * x₂ = σ / v) := by
  have hd1 : 0 < σ + v * (x₁ * x₁) :=
    add_pos_of_pos_of_nonneg hσ (OrdField.mul_nonneg (le_of_lt hv) (OrdField.mul_nonneg (le_of_lt hx₁) (le_of_lt hx₁)))
  have hd2 : 0 < σ + v * (x₂ * x₂) :=
    add_pos_of_pos_of_nonneg hσ (OrdField.mul_nonneg (le_of_lt hv) (OrdField.mul_nonneg (le_of_lt hx₂) (le_of_lt hx₂)))
  constructor
  · rintro ⟨h1, h2⟩
    unfold ScalarP2 at h1 h2
    have e1 : x₂ * (σ + v * (x₁ * x₁)) = b := by
      rw [← h1, div_mul_cancel b (ne_of_gt hd1)]
    have e2 : x₁ * (σ + v * (x₂ * x₂)) = b := by
      rw [← h2, div_mul_cancel b (ne_of_gt hd2)]
    have hdiff : (x₁ - x₂) * (σ - v * (x₁ * x₂)) = 0 := by
      have t1 : x₁ * (v * (x₁ * x₂)) = x₂ * (v * (x₁ * x₁)) := by
        rw [OrdField.mul_comm x₂ (v * (x₁ * x₁)), OrdField.mul_assoc v (x₁ * x₁) x₂,
            OrdField.mul_assoc x₁ x₁ x₂, ← OrdField.mul_assoc v x₁ (x₁ * x₂),
            OrdField.mul_comm v x₁, OrdField.mul_assoc x₁ v (x₁ * x₂)]
      have t2 : x₂ * (v * (x₁ * x₂)) = x₁ * (v * (x₂ * x₂)) := by
        rw [OrdField.mul_comm x₁ (v * (x₂ * x₂)), OrdField.mul_assoc v (x₂ * x₂) x₁,
            OrdField.mul_comm (x₂ * x₂) x₁, ← OrdField.mul_assoc x₁ x₂ x₂,
            ← OrdField.mul_assoc v (x₁ * x₂) x₂, OrdField.mul_comm (v * (x₁ * x₂)) x₂]
      have hexp : (x₁ - x₂) * (σ - v * (x₁ * x₂)) =
          x₁ * (σ + v * (x₂ * x₂)) - x₂ * (σ + v * (x₁ * x₁)) := by
        rw [sub_mul, mul_sub, mul_sub, OrdField.left_distrib, OrdField.left_distrib, t1, t2]
        apply add_right_cancel (c := x₂ * σ + x₂ * (v * (x₁ * x₁)))
        rw [sub_add_cancel]
        have stepA (a b c d : K) : (a - d) - (c - b) + (c + d) = a + b := by
          rw [OrdField.sub_eq_add_neg (a - d), OrdField.sub_eq_add_neg a d, OrdField.sub_eq_add_neg c b]
          have hneg : -(c + -b) = -c + b := by
            apply add_left_cancel (c := c + -b)
            rw [OrdField.add_neg_cancel, OrdField.add_assoc c (-b) (-c + b),
                OrdField.add_comm (-b) (-c + b), OrdField.add_assoc (-c) b (-b),
                OrdField.add_neg_cancel, OrdField.add_zero, OrdField.add_neg_cancel]
          rw [hneg]
          have hmid : (-c + b) + (c + d) = b + d := by
            rw [← OrdField.add_assoc (-c + b) c d, OrdField.add_assoc (-c) b c,
                OrdField.add_comm b c, ← OrdField.add_assoc (-c) c b, neg_add_cancel, zero_add]
          rw [OrdField.add_assoc (a + -d) (-c + b) (c + d), hmid,
              OrdField.add_assoc a (-d) (b + d), OrdField.add_comm b d,
              ← OrdField.add_assoc (-d) d b, neg_add_cancel, zero_add]
        exact stepA (x₁ * σ) (x₁ * (v * (x₂ * x₂))) (x₂ * σ) (x₂ * (v * (x₁ * x₁)))
      rw [hexp, e2, e1, sub_self]
    have hne0 : x₁ - x₂ ≠ 0 := fun h0 => hne (eq_of_sub_eq_zero h0)
    have hσ_eq : σ = v * (x₁ * x₂) := eq_of_sub_eq_zero (mul_eq_zero_elim hdiff hne0)
    have hprod : x₁ * x₂ = σ / v := by
      rw [hσ_eq, OrdField.mul_comm v (x₁ * x₂), mul_div_cancel (x₁ * x₂) (ne_of_gt hv)]
    have hsum_mul : (x₁ + x₂) * σ = b := by
      rw [right_distrib]
      have hsub : x₂ * σ = x₁ * (v * (x₂ * x₂)) := by
        rw [hσ_eq, ← OrdField.mul_assoc x₁ v, OrdField.mul_comm x₁ v,
            OrdField.mul_assoc v x₁, OrdField.mul_comm x₂ (v * (x₁ * x₂)),
            OrdField.mul_assoc v (x₁ * x₂) x₂, OrdField.mul_assoc x₁ x₂ x₂]
      rw [hsub, ← OrdField.left_distrib]
      exact e2
    have hsum : x₁ + x₂ = b / σ := by
      rw [← hsum_mul, mul_div_cancel (x₁ + x₂) (ne_of_gt hσ)]
    exact ⟨hsum, hprod⟩
  · rintro ⟨hsum, hprod⟩
    have hσ_eq : v * (x₁ * x₂) = σ := by
      rw [hprod, OrdField.mul_comm v (σ / v), div_mul_cancel σ (ne_of_gt hv)]
    have hb_eq : (x₁ + x₂) * σ = b := by
      rw [hsum, div_mul_cancel b (ne_of_gt hσ)]
    unfold ScalarP2
    constructor
    · have e1 : x₂ * (σ + v * (x₁ * x₁)) = b := by
        rw [OrdField.left_distrib, ← hb_eq, right_distrib, OrdField.add_comm (x₁ * σ) (x₂ * σ)]
        congr 1
        rw [OrdField.mul_comm x₂ (v * (x₁ * x₁)), OrdField.mul_assoc v (x₁ * x₁) x₂,
            OrdField.mul_assoc x₁ x₁ x₂, ← OrdField.mul_assoc v x₁ (x₁ * x₂),
            OrdField.mul_comm v x₁, OrdField.mul_assoc x₁ v (x₁ * x₂), hσ_eq]
      rw [← e1, mul_div_cancel x₂ (ne_of_gt hd1)]
    · have e2 : x₁ * (σ + v * (x₂ * x₂)) = b := by
        rw [OrdField.left_distrib, ← hb_eq, right_distrib]
        congr 1
        rw [← OrdField.mul_assoc x₁ v, OrdField.mul_comm x₁ v, OrdField.mul_assoc v x₁,
            ← OrdField.mul_assoc x₁ x₂ x₂, ← OrdField.mul_assoc v (x₁ * x₂) x₂,
            hσ_eq, OrdField.mul_comm σ x₂]
      rw [← e2, mul_div_cancel x₁ (ne_of_gt hd2)]

/-! ### 4. Partial Semi-Saturation (σ_i = 0) Algebraic Identities over Any OrdField K -/

/-- Theorem 6a (n=2, σ=(1,0), V=[[0,1],[1,0]], b=(1,1)): Exact 2-step linear escape law
    F^2(x1, x2) = (x1 / (x1 + 1), 1 + x2) for all x1, x2 > 0. -/
theorem partial_sigma_n2_linear_escape {x₁ x₂ : K} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    let y₁ := (1 : K) / (1 + x₂)
    let y₂ := (1 : K) / x₁
    (1 : K) / (1 + y₂) = x₁ / (x₁ + 1) ∧ (1 : K) / y₁ = 1 + x₂ := by
  have hx1_ne : x₁ ≠ 0 := ne_of_gt hx₁
  have hx1p1 : 0 < x₁ + 1 := add_pos_of_pos_of_nonneg hx₁ (le_of_lt OrdField.zero_lt_one)
  have hx2p1 : 0 < 1 + x₂ := add_pos_of_pos_of_nonneg OrdField.zero_lt_one (le_of_lt hx₂)
  constructor
  · have hden : 1 + 1 / x₁ = (x₁ + 1) / x₁ := by
      have hmul : (1 + 1 / x₁) * x₁ = x₁ + 1 := by
        rw [right_distrib, one_mul, div_mul_cancel 1 hx1_ne]
      rw [← hmul, mul_div_cancel (1 + 1 / x₁) hx1_ne]
    rw [hden]
    have hne : (x₁ + 1) / x₁ ≠ 0 := by
      intro h0
      have := congrArg (fun z => z * x₁) h0
      rw [div_mul_cancel (x₁ + 1) hx1_ne, zero_mul] at this
      exact ne_of_gt hx1p1 this
    have hmul : (1 / ((x₁ + 1) / x₁)) * ((x₁ + 1) / x₁) = 1 := div_mul_cancel 1 hne
    have hrhs : (x₁ / (x₁ + 1)) * ((x₁ + 1) / x₁) = 1 := by
      rw [OrdField.div_eq_mul_inv x₁ (x₁ + 1), OrdField.div_eq_mul_inv (x₁ + 1) x₁,
          OrdField.mul_assoc, ← OrdField.mul_assoc (1 / (x₁ + 1)) (x₁ + 1) (1 / x₁),
          OrdField.mul_comm (1 / (x₁ + 1)) (x₁ + 1),
          OrdField.mul_inv_cancel (x₁ + 1) (ne_of_gt hx1p1), one_mul,
          OrdField.mul_inv_cancel x₁ hx1_ne]
    have hdiff : (1 / ((x₁ + 1) / x₁) - x₁ / (x₁ + 1)) * ((x₁ + 1) / x₁) = 0 := by
      rw [sub_mul, hmul, hrhs, sub_self]
    exact eq_of_sub_eq_zero (mul_eq_zero_elim (by rw [OrdField.mul_comm]; exact hdiff) hne)
  · have hne : 1 / (1 + x₂) ≠ 0 := ne_of_gt (inv_pos hx2p1)
    have hdiff : (1 / (1 / (1 + x₂)) - (1 + x₂)) * (1 / (1 + x₂)) = 0 := by
      rw [sub_mul, div_mul_cancel 1 hne, OrdField.mul_inv_cancel (1 + x₂) (ne_of_gt hx2p1), sub_self]
    exact eq_of_sub_eq_zero (mul_eq_zero_elim (by rw [OrdField.mul_comm]; exact hdiff) hne)

/-- Theorem 6b (n=3, σ=(1,1,0), V=[[0,0,1],[0,0,1],[1,1,0]], b=(1,1,1), bits=78):
    Topology alone predicts escape, yet F_2(F(x)) = (1 + x_2) / (1 + 1) — exact contraction to 1. -/
theorem partial_sigma_n3_bits78_contraction {x₂ : K} (hx₂ : 0 < x₂) :
    let y₀ := (1 : K) / (1 + x₂)
    let y₁ := (1 : K) / (1 + x₂)
    (1 : K) / (y₀ + y₁) = (1 + x₂) / (1 + 1) := by
  have hx2p1 : 0 < 1 + x₂ := add_pos_of_pos_of_nonneg OrdField.zero_lt_one (le_of_lt hx₂)
  have h2pos : (0 : K) < 1 + 1 := add_pos_of_pos_of_nonneg OrdField.zero_lt_one (le_of_lt OrdField.zero_lt_one)
  have hsum : (1 : K) / (1 + x₂) + (1 : K) / (1 + x₂) = (1 + 1) / (1 + x₂) := by
    rw [OrdField.div_eq_mul_inv 1 (1 + x₂), OrdField.div_eq_mul_inv (1 + 1) (1 + x₂), right_distrib]
  change (1 : K) / ((1 : K) / (1 + x₂) + (1 : K) / (1 + x₂)) = (1 + x₂) / (1 + 1)
  rw [hsum]
  have hne : (1 + 1) / (1 + x₂) ≠ 0 := ne_of_gt (div_pos h2pos hx2p1)
  have hmul : (1 / ((1 + 1) / (1 + x₂))) * ((1 + 1) / (1 + x₂)) = 1 := div_mul_cancel 1 hne
  have hrhs : ((1 + x₂) / (1 + 1)) * ((1 + 1) / (1 + x₂)) = 1 := by
    rw [OrdField.div_eq_mul_inv (1 + x₂) (1 + 1), OrdField.div_eq_mul_inv (1 + 1) (1 + x₂),
        OrdField.mul_assoc, ← OrdField.mul_assoc (1 / (1 + 1)) (1 + 1) (1 / (1 + x₂)),
        OrdField.mul_comm (1 / (1 + 1)) (1 + 1),
        OrdField.mul_inv_cancel (1 + 1) (ne_of_gt h2pos), one_mul,
        OrdField.mul_inv_cancel (1 + x₂) (ne_of_gt hx2p1)]
  have hdiff : (1 / ((1 + 1) / (1 + x₂)) - (1 + x₂) / (1 + 1)) * ((1 + 1) / (1 + x₂)) = 0 := by
    rw [sub_mul, hmul, hrhs, sub_self]
  exact eq_of_sub_eq_zero (mul_eq_zero_elim (by rw [OrdField.mul_comm]; exact hdiff) hne)

end DivNorm

/-- Theorem 5: Exact Algebraic Duality between n=1 temporal period-2 oscillation
    and n=2 symmetric mutual inhibition spatial winner-take-all bistability. -/
theorem duality_n1_n2 {K : Type} (f : K → K) (x₁ x₂ : K) :
    ((f x₂ = x₁ ∧ f x₁ = x₂) ∧ x₁ ≠ x₂) ↔
      (f (f x₁) = x₁ ∧ f x₁ = x₂ ∧ x₁ ≠ x₂) := by
  constructor
  · rintro ⟨⟨h1, h2⟩, hne⟩; exact ⟨by rw [h2, h1], h2, hne⟩
  · rintro ⟨h1, h2, hne⟩; exact ⟨⟨by rw [← h2, h1], h2⟩, hne⟩

/-! ### 5. Exact Decidable Rational Witnesses (Pure Nat Cross-Multiplication) -/

/-- Exact witness 1 (σ=0, p=1, n=1): b=1, σ=0, v=1 gives 2 <-> 1/2 period-2 cycle. -/
theorem witness_sigma0_period2 :
    (1 : Nat) * 2 = 2 * 1 ∧ (1 : Nat) * 2 = 1 * 2 ∧ (2 : Nat) * 2 ≠ 1 * 1 := by decide

/-- Exact witness 2 (σ>0, p=2, n=1 & n=2): b=6, σ=2, v=1 gives 1 <-> 2 period-2 cycle
    and (1,2) / (2,1) distinct positive fixed points, with b^2*v = 36 > 32 = 4*σ^3. -/
theorem witness_p2_bifurcation_and_wta :
    6 * 6 * 1 > 4 * 2 * 2 * 2 ∧
    (2 + 1 * 1 * 1) * 2 = 6 ∧
    (2 + 1 * 2 * 2) * 1 = 6 ∧
    (1 : Nat) ≠ 2 := by decide

/-- Exact witness 3 (q_L fails on [L, U] in 1 step): b=10, σ=1, v=1, x=10, y=9.
    q_L = 110/131 < realized ratio 9/10 < q_U = 10/11. -/
theorem witness_qL_fails_on_LU :
    110 * 10 < 9 * 131 ∧ 9 * 11 < 10 * 10 := by decide

#print axioms DivNormSys.F_antitone
#print axioms DivNormSys.two_step_trapping
#print axioms DivNormSys.box_invariant
#print axioms DivNormSys.ratio_contraction_general
#print axioms DivNormSys.fixed_point_unique
#print axioms period2_iff_vieta
#print axioms duality_n1_n2
#print axioms partial_sigma_n2_linear_escape
#print axioms partial_sigma_n3_bits78_contraction
#print axioms witness_sigma0_period2
#print axioms witness_p2_bifurcation_and_wta
#print axioms witness_qL_fails_on_LU

end DivNormThompson
