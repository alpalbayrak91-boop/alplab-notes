/-
  Erdos324And252CoreCores.lean
  Pure-Init (0 imports, 0 sorry, 0 decide) Frohman Cores for:
  1. Erdos Problem #324: max-otc/crx-erdos-324 (tree_sha:a148f3fc5e2266efb9165090f3c212a829d59a43)
  2. Erdos Problem #252: miraleung/formal-conjectures-proofs/erdos-252 (commit_sha:1c0bc1e398939d7f6bb512efbb0c844a60a33041)
-/

namespace Erdos324And252Core

theorem strictMono_pow_succ : ∀ (m a b : Nat), a < b → (a + 1) ^ (m + 1) < (b + 1) ^ (m + 1)
  | 0, a, b, hab => by simp; omega
  | m + 1, a, b, hab => by
      have ih := strictMono_pow_succ m a b hab
      rw [Nat.pow_succ, Nat.pow_succ]
      have h1 : (a + 1) ^ (m + 1) * (a + 1) < (b + 1) ^ (m + 1) * (a + 1) :=
        Nat.mul_lt_mul_of_pos_right ih (by omega)
      have h2 : (b + 1) ^ (m + 1) * (a + 1) ≤ (b + 1) ^ (m + 1) * (b + 1) :=
        Nat.mul_le_mul_left ((b + 1) ^ (m + 1)) (by omega)
      exact Nat.lt_of_lt_of_le h1 h2

theorem erdos324_collision_strict_four_order (m a b c d : Nat)
    (_hab : a < b) (hcd : c < d) (hne : ¬ (a = c ∧ b = d)) (hac : a ≤ c)
    (hcol : (a + 1) ^ (m + 1) + (b + 1) ^ (m + 1) = (c + 1) ^ (m + 1) + (d + 1) ^ (m + 1)) :
    a < c ∧ c < d ∧ d < b := by
  have hac_lt : a < c := by
    by_cases heq : a = c
    · subst heq; have hbd_pow : (b + 1) ^ (m + 1) = (d + 1) ^ (m + 1) := by omega
      by_cases hlt : b < d
      · have := strictMono_pow_succ m b d hlt; omega
      · by_cases hgt : d < b
        · have := strictMono_pow_succ m d b hgt; omega
        · exfalso; exact hne ⟨rfl, by omega⟩
    · omega
  have hpow_ac := strictMono_pow_succ m a c hac_lt
  have hdb_lt : d < b := by
    by_cases hle : b ≤ d
    · by_cases heq : b = d
      · subst heq; omega
      · have := strictMono_pow_succ m b d (by omega); omega
    · omega
  exact ⟨hac_lt, hcd, hdb_lt⟩

theorem four_distinct_int_height_floor (y0 y1 y2 y3 : Int)
    (h01 : y0 ≠ y1) (h02 : y0 ≠ y2) (h03 : y0 ≠ y3)
    (h12 : y1 ≠ y2) (h13 : y1 ≠ y3) (h23 : y2 ≠ y3) :
    2 ≤ y0.natAbs ∨ 2 ≤ y1.natAbs ∨ 2 ≤ y2.natAbs ∨ 2 ≤ y3.natAbs := by omega

theorem three_term_height_zero_knockout :
    ∃ y0 y1 y2 : Int, y0 ≠ y1 ∧ y0 ≠ y2 ∧ y1 ≠ y2 ∧ y0 + y1 + y2 = 0 ∧
      y0.natAbs ≤ 1 ∧ y1.natAbs ≤ 1 ∧ y2.natAbs ≤ 1 := ⟨-1, 0, 1, by omega⟩

def degSum (c0 c1 c2 c3 d0 d1 d2 d3 e : Int) : Int :=
  (if d0 = e then c0 else 0) + (if d1 = e then c1 else 0) +
  (if d2 = e then c2 else 0) + (if d3 = e then c3 else 0)

theorem two_mark_no_vanishing_pair_forces_constant (c0 c1 c2 c3 d0 d1 d2 d3 : Int)
    (hc : c0 ≠ 0 ∧ c1 ≠ 0 ∧ c2 ≠ 0 ∧ c3 ≠ 0)
    (hz : ∀ e : Int, degSum c0 c1 c2 c3 d0 d1 d2 d3 e = 0)
    (hnp : (d0 = d1 → c0 + c1 ≠ 0) ∧ (d0 = d2 → c0 + c2 ≠ 0) ∧ (d0 = d3 → c0 + c3 ≠ 0)) :
    d0 = d1 ∧ d0 = d2 ∧ d0 = d3 := by
  have h0 := hz d0; have h1 := hz d1; have h2 := hz d2; have h3 := hz d3
  by_cases e1 : d1 = d0 <;> by_cases e2 : d2 = d0 <;> by_cases e3 : d3 = d0
  · exact ⟨e1.symm, e2.symm, e3.symm⟩
  · have n03 : d0 ≠ d3 := fun h => e3 h.symm
    have n13 : d1 ≠ d3 := fun h => e3 (h.symm.trans e1)
    have n23 : d2 ≠ d3 := fun h => e3 (h.symm.trans e2)
    simp only [degSum, n03, n13, n23, ↓reduceIte] at h3; exfalso; exact hc.2.2.2 (by omega)
  · have n02 : d0 ≠ d2 := fun h => e2 h.symm
    have n12 : d1 ≠ d2 := fun h => e2 (h.symm.trans e1)
    have n32 : d3 ≠ d2 := fun h => e2 (h.symm.trans e3)
    simp only [degSum, n02, n12, n32, ↓reduceIte] at h2; exfalso; exact hc.2.2.1 (by omega)
  · simp only [degSum, e1, e2, e3, ↓reduceIte] at h0; exfalso; exact hnp.1 e1.symm (by omega)
  · have n01 : d0 ≠ d1 := fun h => e1 h.symm
    have n21 : d2 ≠ d1 := fun h => e1 (h.symm.trans e2)
    have n31 : d3 ≠ d1 := fun h => e1 (h.symm.trans e3)
    simp only [degSum, n01, n21, n31, ↓reduceIte] at h1; exfalso; exact hc.2.1 (by omega)
  · simp only [degSum, e1, e2, e3, ↓reduceIte] at h0; exfalso; exact hnp.2.1 e2.symm (by omega)
  · simp only [degSum, e1, e2, e3, ↓reduceIte] at h0; exfalso; exact hnp.2.2 e3.symm (by omega)
  · simp only [degSum, e1, e2, e3, ↓reduceIte] at h0; exfalso; exact hc.1 (by omega)

theorem two_mark_vanishing_pair_nonconstant_knockout :
    (∀ e : Int, degSum 1 (-1) 1 (-1) 0 0 1 1 e = 0) ∧ (0 : Int) ≠ 1 := by
  refine ⟨fun e => ?_, by omega⟩
  by_cases h0 : (0 : Int) = e <;> by_cases h1 : (1 : Int) = e <;>
    simp only [degSum, h0, h1, ↓reduceIte] <;> omega

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem dvd_fact : ∀ (d B : Nat), 1 ≤ d → d ≤ B → ∃ q, fact B = d * q
  | _, 0, hd1, _ => absurd hd1 (by omega)
  | d, B + 1, hd1, hle => by
      by_cases htop : d = B + 1
      · subst htop; exact ⟨fact B, rfl⟩
      · rcases dvd_fact d B hd1 (by omega) with ⟨q, hq⟩
        refine ⟨(B + 1) * q, ?_⟩
        dsimp [fact]; rw [hq, ← Nat.mul_assoc, Nat.mul_comm (B + 1) d, Nat.mul_assoc]

theorem eq_one_of_one_add_mul_eq_mul (g X a : Nat) (h : 1 + g * X = g * a) : g = 1 := by
  by_cases hg0 : g = 0
  · subst hg0; simp at h
  · by_cases hg1 : g = 1
    · exact hg1
    · by_cases hle : a ≤ X
      · have := Nat.mul_le_mul_left g hle; omega
      · have hstep := Nat.mul_le_mul_left g (by omega : X + 1 ≤ a)
        rw [Nat.mul_add, Nat.mul_one] at hstep; omega

def gridP (B M s : Nat) : Nat := 1 + fact B * (M + s)

theorem gridP_pairwise_coprime (B M s1 s2 g : Nat) (hlt : s1 < s2) (hspan : s2 - s1 ≤ B)
    (hd1 : ∃ a, gridP B M s1 = g * a) (hd2 : ∃ b, gridP B M s2 = g * b) : g = 1 := by
  rcases hd1 with ⟨a, ha⟩; rcases hd2 with ⟨b, hb⟩
  have hg_pos : 0 < g := by
    by_cases h0 : g = 0
    · subst h0; simp [gridP] at ha
    · omega
  rcases dvd_fact (s2 - s1) B (by omega) hspan with ⟨q, hq⟩
  have hdiff : fact B * (s2 - s1) = g * (b - a) := by
    have hadd : M + s1 + (s2 - s1) = M + s2 := by omega
    have hmul : gridP B M s1 + fact B * (s2 - s1) = gridP B M s2 := by
      dsimp [gridP]; rw [Nat.add_assoc, ← Nat.mul_add, hadd]
    have hab_le : a ≤ b := by
      by_cases hgt : b < a
      · have := Nat.mul_lt_mul_of_pos_left hgt hg_pos; omega
      · omega
    rw [ha, hb] at hmul
    have hsub : g * b - g * a = g * (b - a) := (Nat.mul_sub_left_distrib g b a).symm; omega
  have hmul_d : (s2 - s1) + (fact B * (s2 - s1)) * (M + s1) = g * (a * (s2 - s1)) := by
    have h1 := congrArg (fun z => z * (s2 - s1)) ha; dsimp [gridP] at h1
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc (fact B), Nat.mul_comm (M + s1) (s2 - s1),
      ← Nat.mul_assoc (fact B), Nat.mul_assoc g a (s2 - s1)] at h1; exact h1
  rw [hdiff, Nat.mul_assoc g (b - a) (M + s1)] at hmul_d
  let k := a * (s2 - s1) - (b - a) * (M + s1)
  have hsub_k : g * (a * (s2 - s1)) - g * ((b - a) * (M + s1)) = g * k :=
    (Nat.mul_sub_left_distrib g (a * (s2 - s1)) ((b - a) * (M + s1))).symm
  have hd_div : s2 - s1 = g * k := by omega
  have hfact_div : fact B = g * (k * q) := by rw [hq, hd_div, Nat.mul_assoc]
  dsimp [gridP] at ha; rw [hfact_div, Nat.mul_assoc] at ha
  exact eq_one_of_one_add_mul_eq_mul g ((k * q) * (M + s1)) a ha

theorem gridP_span_overflow_collision_knockout :
    gridP 2 0 1 = 3 * 1 ∧ gridP 2 0 4 = 3 * 3 ∧ (4 - 1 > 2) := by simp [gridP, fact]

end Erdos324And252Core
