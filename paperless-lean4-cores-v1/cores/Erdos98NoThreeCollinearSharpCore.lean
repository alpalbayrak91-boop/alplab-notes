-- Erdos98NoThreeCollinearSharpCore.lean — Pure-Init (<=150 lines, 0-import, 0-decide)
namespace Erdos98NoThreeCollinearCore
abbrev Pt := Int × Int
def collinear3 (p q r : Pt) : Prop := (q.1 - p.1) * (r.2 - p.2) = (q.2 - p.2) * (r.1 - p.1)
def distSq (p q : Pt) : Int := (p.1 - q.1) * (p.1 - q.1) + (p.2 - q.2) * (p.2 - q.2)
def rangeSum (f : Nat → Nat) : Nat → Nat → Nat
  | _, 0 => 0 | L, len + 1 => f L + rangeSum f (L + 1) len
theorem sq_diff_linear (c a b : Int) :
    (c - a) * (c - a) - (c - b) * (c - b) = 2 * ((b - a) * c) - (b * b - a * a) := by
  simp only [Int.sub_mul, Int.mul_sub]; rw [Int.mul_comm c a, Int.mul_comm c b]; omega
theorem perp_bisector_orth_diff {a b c1 c2 : Pt} (h1 : distSq c1 a = distSq c1 b) (h2 : distSq c2 a = distSq c2 b) :
    (b.1 - a.1) * (c2.1 - c1.1) + (b.2 - a.2) * (c2.2 - c1.2) = 0 := by
  simp only [distSq] at h1 h2
  have s1 := sq_diff_linear c1.1 a.1 b.1; have s2 := sq_diff_linear c1.2 a.2 b.2
  have s3 := sq_diff_linear c2.1 a.1 b.1; have s4 := sq_diff_linear c2.2 a.2 b.2
  have e : 2 * ((b.1 - a.1) * (c2.1 - c1.1) + (b.2 - a.2) * (c2.2 - c1.2)) = 0 := by simp only [Int.mul_add, Int.mul_sub]; omega
  omega
theorem orth_pair_det_zero {dx dy u1 v1 u2 v2 : Int} (hne : dx ≠ 0 ∨ dy ≠ 0)
    (h1 : dx * u1 + dy * v1 = 0) (h2 : dx * u2 + dy * v2 = 0) : u1 * v2 = v1 * u2 := by
  have hx : dx * (u1 * v2 - v1 * u2) = 0 := by
    have t1 : dx * u1 = -(dy * v1) := (by omega); have t2 : dx * u2 = -(dy * v2) := (by omega)
    rw [Int.mul_sub, ← Int.mul_assoc dx u1 v2, Int.mul_left_comm dx v1 u2, t1, t2, Int.neg_mul, Int.mul_neg, Int.mul_assoc dy v1 v2, Int.mul_left_comm v1 dy v2]; omega
  have hy : dy * (u1 * v2 - v1 * u2) = 0 := by
    have t1 : dy * v1 = -(dx * u1) := (by omega); have t2 : dy * v2 = -(dx * u2) := (by omega)
    rw [Int.mul_sub, Int.mul_left_comm dy u1 v2, ← Int.mul_assoc dy v1 u2, t1, t2, Int.mul_neg, Int.neg_mul, Int.mul_left_comm u1 dx u2, Int.mul_assoc dx u1 u2]; omega
  have hz : u1 * v2 - v1 * u2 = 0 := hne.elim (fun h => (Int.mul_eq_zero.mp hx).resolve_left h) (fun h => (Int.mul_eq_zero.mp hy).resolve_left h)
  omega
theorem equidistant_three_collinear {a b c1 c2 c3 : Pt} (hab : a ≠ b) (h1 : distSq c1 a = distSq c1 b) (h2 : distSq c2 a = distSq c2 b) (h3 : distSq c3 a = distSq c3 b) : collinear3 c1 c2 c3 :=
  orth_pair_det_zero (by
    by_cases hx : b.1 - a.1 = 0
    · exact Or.inr (fun hy => hab (Prod.ext (by omega) (by omega)))
    · exact Or.inl hx) (perp_bisector_orth_diff h1 h2) (perp_bisector_orth_diff h1 h3)
theorem two_mul_le_sq_add_sq (a b : Nat) : 2 * (a * b) ≤ a * a + b * b := by
  by_cases h : a ≤ b
  · obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩; simp only [Nat.mul_add, Nat.add_mul]; rw [Nat.mul_comm d a]; omega
  · obtain ⟨d, rfl⟩ : ∃ d, a = b + d := ⟨a - b, by omega⟩; simp only [Nat.mul_add, Nat.add_mul]; rw [Nat.mul_comm d b]; omega
theorem cross_sum_bound (m : Nat → Nat) (x : Nat) :
    ∀ k L, 2 * (rangeSum m L k * x) ≤ rangeSum (fun i => m i * m i) L k + k * (x * x)
  | 0, _ => by simp [rangeSum]
  | k + 1, L => by
    simp only [rangeSum]; have ih := cross_sum_bound m x k (L + 1); have h0 := two_mul_le_sq_add_sq (m L) x
    have hmul : 2 * ((m L + rangeSum m (L + 1) k) * x) = 2 * (m L * x) + 2 * (rangeSum m (L + 1) k * x) := by rw [Nat.add_mul, Nat.mul_add]
    have hk : (k + 1) * (x * x) = x * x + k * (x * x) := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    omega
theorem nat_cauchy_schwarz (m : Nat → Nat) :
    ∀ k L, rangeSum m L k * rangeSum m L k ≤ k * rangeSum (fun i => m i * m i) L k
  | 0, _ => by simp [rangeSum]
  | k + 1, L => by
    simp only [rangeSum]; have ih := nat_cauchy_schwarz m k (L + 1); have hcr := cross_sum_bound m (m L) k (L + 1)
    have hL : (m L + rangeSum m (L + 1) k) * (m L + rangeSum m (L + 1) k) = m L * m L + 2 * (rangeSum m (L + 1) k * m L) + rangeSum m (L + 1) k * rangeSum m (L + 1) k := by simp only [Nat.add_mul, Nat.mul_add]; rw [Nat.mul_comm (m L) (rangeSum m (L + 1) k)]; omega
    have hR : (k + 1) * (m L * m L + rangeSum (fun i => m i * m i) (L + 1) k) = m L * m L + (rangeSum (fun i => m i * m i) (L + 1) k + k * (m L * m L)) + k * rangeSum (fun i => m i * m i) (L + 1) k := by simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]; omega
    omega
theorem rangeSum_pairs_add_self (m : Nat → Nat) :
    ∀ k L, rangeSum (fun i => m i * (m i - 1)) L k + rangeSum m L k = rangeSum (fun i => m i * m i) L k
  | 0, _ => by simp [rangeSum]
  | k + 1, L => by
    simp only [rangeSum]; have ih := rangeSum_pairs_add_self m k (L + 1)
    have h0 : m L * (m L - 1) + m L = m L * m L := by cases h : m L with | zero => rfl | succ t => simp [Nat.mul_succ]
    omega
theorem apex_isosceles_lower_bound {n k : Nat} (m : Nat → Nat) (hsum : rangeSum m 0 k = n - 1) :
    (n - 1) * (n - 1) ≤ k * (rangeSum (fun i => m i * (m i - 1)) 0 k + (n - 1)) := by
  rw [← hsum, rangeSum_pairs_add_self]; exact nat_cauchy_schwarz m k 0
theorem szemeredi_noThreeCollinear_linear_distance_bound {n k T : Nat} (hn : 2 ≤ n)
    (hlow : n * (n - 1) * (n - 1) ≤ k * (2 * T + n * (n - 1))) (hbis : T ≤ n * (n - 1)) : n - 1 ≤ 3 * k := by
  have hmid : (n - 1) * (n * (n - 1)) ≤ (3 * k) * (n * (n - 1)) := by
    calc (n - 1) * (n * (n - 1)) = n * (n - 1) * (n - 1) := by ac_rfl
      _ ≤ k * (2 * T + n * (n - 1)) := hlow
      _ ≤ k * (2 * (n * (n - 1)) + n * (n - 1)) := Nat.mul_le_mul_left k (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hbis) _)
      _ = (3 * k) * (n * (n - 1)) := by rw [show 2 * (n * (n - 1)) + n * (n - 1) = 3 * (n * (n - 1)) by omega, ← Nat.mul_assoc, Nat.mul_comm k 3]
  exact Nat.le_of_mul_le_mul_right hmid (Nat.mul_pos (by omega) (by omega))
theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by cases x with | ofNat n => exact Int.natCast_nonneg (n * n) | negSucc n => exact Int.natCast_nonneg _
theorem circle_eq_expand {c p q : Pt} (h : distSq c p = distSq c q) :
    (2 * (p.1 - c.1)) * (q.1 - p.1) + (2 * (p.2 - c.2)) * (q.2 - p.2) + ((q.1 - p.1) * (q.1 - p.1) + (q.2 - p.2) * (q.2 - p.2)) = 0 := by
  simp only [distSq] at h
  have hx : (c.1 - q.1) * (c.1 - q.1) - (c.1 - p.1) * (c.1 - p.1) = (2 * (p.1 - c.1)) * (q.1 - p.1) + (q.1 - p.1) * (q.1 - p.1) := by
    simp only [Int.sub_mul, Int.mul_sub]; rw [Int.mul_comm q.1 c.1, Int.mul_comm p.1 c.1, Int.mul_comm q.1 p.1, Int.mul_assoc 2 p.1 q.1, Int.mul_assoc 2 c.1 q.1, Int.mul_assoc 2 p.1 p.1, Int.mul_assoc 2 c.1 p.1]; omega
  have hy : (c.2 - q.2) * (c.2 - q.2) - (c.2 - p.2) * (c.2 - p.2) = (2 * (p.2 - c.2)) * (q.2 - p.2) + (q.2 - p.2) * (q.2 - p.2) := by
    simp only [Int.sub_mul, Int.mul_sub]; rw [Int.mul_comm q.2 c.2, Int.mul_comm p.2 c.2, Int.mul_comm q.2 p.2, Int.mul_assoc 2 p.2 q.2, Int.mul_assoc 2 c.2 q.2, Int.mul_assoc 2 p.2 p.2, Int.mul_assoc 2 c.2 p.2]; omega
  omega
theorem circle_coord_dichotomy {A B u1 u2 v1 v2 : Int} (hcol : u1 * v2 = u2 * v1) (hnorm : u1 * u1 + u2 * u2 ≠ 0)
    (eq1 : A * u1 + B * u2 + (u1 * u1 + u2 * u2) = 0) (eq2 : A * v1 + B * v2 + (v1 * v1 + v2 * v2) = 0) : v1 = 0 ∨ u1 = v1 := by
  have hcomb : v1 * (u1 * u1 + u2 * u2) = u1 * (v1 * v1 + v2 * v2) := by
    have t1 := congrArg (v1 * ·) eq1; rw [Int.mul_add, Int.mul_add, Int.mul_zero] at t1
    have t2 := congrArg (u1 * ·) eq2; rw [Int.mul_add, Int.mul_add, Int.mul_zero] at t2
    have s1 : v1 * (A * u1) = u1 * (A * v1) := by ac_rfl
    have s2 : v1 * (B * u2) = u1 * (B * v2) := by
      calc v1 * (B * u2) = B * (u2 * v1) := by ac_rfl
        _ = B * (u1 * v2) := by rw [← hcol]
        _ = u1 * (B * v2) := by ac_rfl
    omega
  have hfac : v1 * (u1 - v1) * (u1 * u1 + u2 * u2) = 0 := by
    have hm := congrArg (u1 * ·) hcomb
    have hsq : u1 * (u1 * (v1 * v1 + v2 * v2)) = v1 * v1 * (u1 * u1 + u2 * u2) := by
      simp only [Int.mul_add]; have ha : u1 * (u1 * (v1 * v1)) = v1 * v1 * (u1 * u1) := by ac_rfl
      have hb : u1 * (u1 * (v2 * v2)) = v1 * v1 * (u2 * u2) := by
        calc u1 * (u1 * (v2 * v2)) = (u1 * v2) * (u1 * v2) := by ac_rfl
          _ = (u2 * v1) * (u2 * v1) := by rw [hcol]
          _ = v1 * v1 * (u2 * u2) := by ac_rfl
      omega
    have hdif : v1 * (u1 - v1) * (u1 * u1 + u2 * u2) = u1 * (v1 * (u1 * u1 + u2 * u2)) - v1 * v1 * (u1 * u1 + u2 * u2) := by simp only [Int.mul_sub, Int.sub_mul]; ac_rfl
    omega
  rcases Int.mul_eq_zero.mp ((Int.mul_eq_zero.mp hfac).resolve_right hnorm) with h | h
  · exact Or.inl h
  · exact Or.inr (by omega)
theorem circle_noThreeCollinear {c p q r : Pt} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (h1 : distSq c p = distSq c q) (h2 : distSq c p = distSq c r) : ¬ collinear3 p q r := by
  intro hcol; have eq1 := circle_eq_expand h1; have eq2 := circle_eq_expand h2
  have hnorm : (q.1 - p.1) * (q.1 - p.1) + (q.2 - p.2) * (q.2 - p.2) ≠ 0 := by
    intro hz; have hu1 := int_sq_nonneg (q.1 - p.1); have hu2 := int_sq_nonneg (q.2 - p.2)
    have h10 : q.1 - p.1 = 0 := (Int.mul_eq_zero.mp (by omega : (q.1 - p.1) * (q.1 - p.1) = 0)).elim id id
    have h20 : q.2 - p.2 = 0 := (Int.mul_eq_zero.mp (by omega : (q.2 - p.2) * (q.2 - p.2) = 0)).elim id id
    exact hpq (Prod.ext (by omega) (by omega))
  have hv1 := circle_coord_dichotomy hcol hnorm eq1 eq2
  have hv2 := circle_coord_dichotomy (A := 2 * (p.2 - c.2)) (B := 2 * (p.1 - c.1)) hcol.symm (by omega) (by omega) (by omega)
  rcases hv1 with h10 | h1e <;> rcases hv2 with h20 | h2e
  · exact hpr (Prod.ext (by omega) (by omega))
  · have hu1 : q.1 - p.1 = 0 := (Int.mul_eq_zero.mp (by rw [hcol, h10, Int.mul_zero])).resolve_right (fun h => hpr (Prod.ext (by omega) (by omega)))
    exact hqr (Prod.ext (by omega) (by omega))
  · have hu2 : q.2 - p.2 = 0 := (Int.mul_eq_zero.mp (by rw [← hcol, h20, Int.mul_zero])).resolve_right (fun h => hpr (Prod.ext (by omega) (by omega)))
    exact hqr (Prod.ext (by omega) (by omega))
  · exact hqr (Prod.ext (by omega) (by omega))
def oct8 : Fin 8 → Pt
  | ⟨0, _⟩ => (3, 4) | ⟨1, _⟩ => (4, 3) | ⟨2, _⟩ => (4, -3) | ⟨3, _⟩ => (3, -4)
  | ⟨4, _⟩ => (-3, -4) | ⟨5, _⟩ => (-4, -3) | ⟨6, _⟩ => (-4, 3) | ⟨7, _⟩ => (-3, 4)
theorem cocircular_oct8_noThreeCollinear_knockout :
    (∀ i : Fin 8, distSq (0, 0) (oct8 i) = 25) ∧ (∀ i j k : Fin 8, i ≠ j → j ≠ k → i ≠ k → ¬ collinear3 (oct8 i) (oct8 j) (oct8 k)) := by
  have hrad : ∀ i : Fin 8, distSq (0, 0) (oct8 i) = 25 := by
    intro ⟨i, hi⟩; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  refine ⟨hrad, fun i j k hij hjk hik => ?_⟩
  have hinj : ∀ a b : Fin 8, oct8 a = oct8 b → a = b := by
    intro ⟨a, ha⟩ ⟨b, hb⟩ h
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases (show b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [oct8] at h <;> rfl
  exact circle_noThreeCollinear (fun h => hij (hinj i j h)) (fun h => hik (hinj i k h)) (fun h => hjk (hinj j k h)) ((hrad i).trans (hrad j).symm) ((hrad i).trans (hrad k).symm)
#print axioms equidistant_three_collinear
#print axioms szemeredi_noThreeCollinear_linear_distance_bound
#print axioms circle_noThreeCollinear
#print axioms cocircular_oct8_noThreeCollinear_knockout
end Erdos98NoThreeCollinearCore
