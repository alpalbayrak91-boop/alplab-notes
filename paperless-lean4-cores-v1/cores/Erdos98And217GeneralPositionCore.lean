/- Erdos98And217GeneralPositionCore.lean: Pure-Init (<= 150 lines, 0 imports, 0 sorry, 0 decide)
   Source: DavidAvezzano/erdos-98-lean (commit_sha: f407e59e5f60057d67b2a003d2c538127d8e75aa,
   PALOMAR-2026-12-24-000240, 609 files / 59,047 lines) + Erdos #98 -> #217 crescent transfer. -/
namespace Erdos98And217Core
def pow2 : Nat → Nat | 0 => 1 | k + 1 => 2 * pow2 k
def geomSum : Nat → Nat | 0 => 0 | k + 1 => geomSum k + pow2 k
def rangeSum (g : Nat → Nat) : Nat → Nat → Nat
  | _, 0 => 0 | L, len + 1 => g L + rangeSum g (L + 1) len
theorem geomSum_add_one (r : Nat) : geomSum r + 1 = pow2 r := by
  induction r with | zero => rfl | succ r ih => simp [geomSum, pow2]; omega
theorem dyadic_threshold_sum_le_twice {r dCap : Nat} (hd : pow2 r ≤ dCap) :
    geomSum (r + 1) ≤ 2 * dCap := by
  have h1 := geomSum_add_one (r + 1); simp [pow2] at h1; omega
theorem single_width_heavy_abundance {m a w sCard lCard hCard sigCard : Nat} (ha : 0 < a)
    (hm : m ≤ a * w * sCard) (ht : w * w * sigCard ≤ a * m)
    (hL : 2 * (a * a) * lCard ≤ sigCard * w) (hcov : sCard ≤ lCard + hCard) :
    m ≤ 2 * a * (w * hCard) := by
  have hLs : a * (2 * (a * w * lCard)) ≤ a * m := by
    calc a * (2 * (a * w * lCard)) = w * (2 * (a * a) * lCard) := by
          simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ w * (sigCard * w) := Nat.mul_le_mul_left w hL
      _ = w * w * sigCard := by simp [Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ a * m := ht
  have hLm : 2 * (a * w * lCard) ≤ m := Nat.le_of_mul_le_mul_left hLs ha
  have hcs : a * w * sCard ≤ a * w * lCard + a * (w * hCard) := by
    calc a * w * sCard ≤ a * w * (lCard + hCard) := Nat.mul_le_mul_left (a * w) hcov
      _ = a * w * lCard + a * (w * hCard) := by rw [Nat.mul_add, Nat.mul_assoc a w hCard]
  have h2h : 2 * a * (w * hCard) = 2 * (a * (w * hCard)) := Nat.mul_assoc 2 a (w * hCard)
  omega
theorem retained_rich_comparisons_lower {iCard n3 a3 kCap poorCard retCard compCard : Nat}
    (hscales : iCard * n3 ≤ 8 * a3 * compCard) (hsplit : poorCard + retCard = compCard)
    (hpoor : poorCard ≤ 3 * kCap * n3) (hI : 48 * a3 * kCap ≤ iCard) :
    iCard * n3 ≤ 16 * a3 * retCard := by
  have h16 : 2 * (iCard * n3) ≤ 16 * a3 * poorCard + 16 * a3 * retCard := by
    have h2 : 2 * (iCard * n3) ≤ 16 * a3 * compCard := by
      calc 2 * (iCard * n3) ≤ 2 * (8 * a3 * compCard) := Nat.mul_le_mul_left 2 hscales
        _ = 16 * a3 * compCard := by
            rw [Nat.mul_assoc 8 a3 compCard, ← Nat.mul_assoc 2 8, show 2 * 8 = 16 from rfl, ← Nat.mul_assoc]
    rw [← hsplit, Nat.mul_add] at h2; exact h2
  have hp16 : 16 * a3 * poorCard ≤ 48 * a3 * kCap * n3 := by
    calc 16 * a3 * poorCard ≤ 16 * a3 * (3 * kCap * n3) := Nat.mul_le_mul_left (16 * a3) hpoor
      _ = 48 * a3 * kCap * n3 := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have hIn : 48 * a3 * kCap * n3 ≤ iCard * n3 := Nat.mul_le_mul_right n3 hI
  omega
theorem le_of_sq_le_sq {x y : Nat} (h : x * x ≤ y * y) : x ≤ y := by
  by_cases hle : x ≤ y
  · exact hle
  · have hy1 : y + 1 ≤ x := by omega
    have hsq : (y + 1) * (y + 1) ≤ x * x := Nat.mul_le_mul hy1 hy1
    have hexp : (y + 1) * (y + 1) = y * y + y + (y + 1) := by
      simp [Nat.mul_add, Nat.add_mul, Nat.add_assoc]
    omega
theorem cell_peak_from_second_moment {d35 g m2 a n : Nat}
    (ha : 0 < a) (hg2 : g * g ≤ m2) (hm2 : (d35 * d35) * m2 ≤ a * (n * n)) :
    d35 * g ≤ a * n := by
  apply le_of_sq_le_sq
  calc (d35 * g) * (d35 * g) = (d35 * d35) * (g * g) := by
        simp [Nat.mul_left_comm, Nat.mul_comm]
    _ ≤ (d35 * d35) * m2 := Nat.mul_le_mul_left (d35 * d35) hg2
    _ ≤ a * (n * n) := hm2
    _ ≤ (a * a) * (n * n) := Nat.mul_le_mul_right (n * n) (by
        simpa using Nat.mul_le_mul_right a ha)
    _ = (a * n) * (a * n) := by simp [Nat.mul_left_comm, Nat.mul_comm]
theorem reciprocal_square_telescoping {g : Nat → Nat} {L len B : Nat}
    (h : ∀ j, j < len → (L + j + 1) * (L + j + 1) * g (L + j) ≤ B) :
    L * rangeSum g L len ≤ B := by
  induction len generalizing L with
  | zero => simp [rangeSum]
  | succ m ih =>
    have h0 : (L + 1) * (L + 1) * g L ≤ B := by simpa using h 0 (Nat.zero_lt_succ m)
    have hrec : (L + 1) * rangeSum g (L + 1) m ≤ B := ih (fun j hj => by
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h (j + 1) (Nat.succ_lt_succ hj))
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos L)
    unfold rangeSum
    calc (L + 1) * (L * (g L + rangeSum g (L + 1) m))
      _ = L * ((L + 1) * g L) + L * ((L + 1) * rangeSum g (L + 1) m) := by
          simp [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ (L + 1) * ((L + 1) * g L) + L * B :=
          Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_succ L)) (Nat.mul_le_mul_left L hrec)
      _ ≤ B + L * B := Nat.add_le_add_right (by simpa [Nat.mul_assoc] using h0) (L * B)
      _ = (L + 1) * B := by simp [Nat.add_mul, Nat.add_comm]
theorem many_width_fourth_point_bound {L iCard n a3 M b digits fee retCard D origins targetSum : Nat}
    (hi : 0 < iCard) (hn : 0 < n) (hret : iCard * (n * n * n) ≤ 16 * a3 * retCard)
    (hD : n ≤ 3 * D) (horig_lo : retCard * D ≤ origins)
    (horig_hi : origins ≤ M * digits * targetSum)
    (htop : L * targetSum ≤ fee * (n * n * n * n)) (hdig : digits ≤ b * iCard) :
    L ≤ 48 * a3 * M * b * fee := by
  have hn4 : 0 < n * n * n * n := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hn hn) hn) hn
  have hmid : iCard * (n * n * n * n) ≤ 48 * a3 * M * digits * targetSum := by
    calc iCard * (n * n * n * n) = (iCard * (n * n * n)) * n := by simp [Nat.mul_assoc]
      _ ≤ (16 * a3 * retCard) * (3 * D) := Nat.mul_le_mul hret hD
      _ = 48 * a3 * (retCard * D) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ 48 * a3 * origins := Nat.mul_le_mul_left (48 * a3) horig_lo
      _ ≤ 48 * a3 * (M * digits * targetSum) := Nat.mul_le_mul_left (48 * a3) horig_hi
      _ = 48 * a3 * M * digits * targetSum := by simp [Nat.mul_assoc]
  have hall : L * (iCard * (n * n * n * n)) ≤ (48 * a3 * M * b * fee) * (iCard * (n * n * n * n)) := by
    calc L * (iCard * (n * n * n * n)) ≤ L * (48 * a3 * M * digits * targetSum) := Nat.mul_le_mul_left L hmid
      _ = (48 * a3 * M * digits) * (L * targetSum) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ (48 * a3 * M * (b * iCard)) * (fee * (n * n * n * n)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left (48 * a3 * M) hdig) htop
      _ = (48 * a3 * M * b * fee) * (iCard * (n * n * n * n)) := by
          simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  exact Nat.le_of_mul_le_mul_right hall (Nat.mul_pos hi hn4)
theorem erdos98_growth_forces_erdos217_finite {nCap n : Nat} (h : Nat → Nat)
    (h98 : ∀ m, nCap ≤ m → m ≤ h m) (hn_pos : 0 < n) (hh_le : h n ≤ n - 1) : n < nCap := by
  by_cases hge : nCap ≤ n
  · have := h98 n hge; omega
  · omega
theorem erdos217_zero_unguarded_nat_sub_defect :
    0 - 1 = 0 ∧ ∀ m : Nat, ¬ (1 ≤ m ∧ m ≤ 0 - 1) := ⟨rfl, fun _ h => by omega⟩
abbrev Pt := Int × Int
def collinear3 (p q r : Pt) : Prop := (q.1 - p.1) * (r.2 - p.2) = (q.2 - p.2) * (r.1 - p.1)
def distSq (p q : Pt) : Int := (p.1 - q.1) * (p.1 - q.1) + (p.2 - q.2) * (p.2 - q.2)
def p5 : Fin 5 → Pt
  | ⟨0, _⟩ => (0, 0) | ⟨1, _⟩ => (3, 4) | ⟨2, _⟩ => (-3, 4) | ⟨3, _⟩ => (4, 3) | ⟨4, _⟩ => (-4, 3)
theorem drop_noFourConcyclic_breaks_L1_knockout :
    (∀ i j k : Fin 5, i ≠ j → j ≠ k → i ≠ k → ¬ collinear3 (p5 i) (p5 j) (p5 k)) ∧
    distSq (p5 ⟨0, by omega⟩) (p5 ⟨1, by omega⟩) = 25 ∧ distSq (p5 ⟨0, by omega⟩) (p5 ⟨2, by omega⟩) = 25 ∧
    distSq (p5 ⟨0, by omega⟩) (p5 ⟨3, by omega⟩) = 25 ∧ distSq (p5 ⟨0, by omega⟩) (p5 ⟨4, by omega⟩) = 25 := by
  refine ⟨fun ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ hij hjk hik => ?_, rfl, rfl, rfl, rfl⟩
  have h1 : i ≠ j := fun h => hij (Fin.ext h)
  have h2 : j ≠ k := fun h => hjk (Fin.ext h)
  have h3 : i ≠ k := fun h => hik (Fin.ext h)
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
  simp [p5, collinear3] at h1 h2 h3 ⊢ <;> omega
theorem axis_sq_diff_eq (cx u v : Int) :
    (cx - u) * (cx - u) - (cx - v) * (cx - v) = (u - v) * (u + v - (cx + cx)) := by
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_add]
  rw [Int.mul_comm u cx, Int.mul_comm v cx, Int.mul_comm v u]
  omega
theorem drop_noThreeCollinear_axis_noFourConcyclic_knockout
    {c : Pt} {x1 x2 x3 : Int} (h12 : x1 < x2) (h23 : x2 < x3) :
    ¬ (distSq c (x1, 0) = distSq c (x2, 0) ∧ distSq c (x2, 0) = distSq c (x3, 0)) := by
  rintro ⟨he12, he23⟩; simp only [distSq] at he12 he23
  have hz1 : (x1 - x2) * (x1 + x2 - (c.1 + c.1)) = 0 := by rw [← axis_sq_diff_eq c.1 x1 x2]; omega
  have hz2 : (x2 - x3) * (x2 + x3 - (c.1 + c.1)) = 0 := by rw [← axis_sq_diff_eq c.1 x2 x3]; omega
  rcases Int.mul_eq_zero.mp hz1 with hbad | hmid1
  · omega
  · rcases Int.mul_eq_zero.mp hz2 with hbad2 | hmid2 <;> omega
end Erdos98And217Core
