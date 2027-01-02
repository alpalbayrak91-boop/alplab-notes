-- Erdos885FactorGridAnd394N20Core.lean — Pure-Init (<=150 lines, 0-import, 0-decide)
namespace Erdos885And394N20Core
def absDiffNat (a b : Nat) : Nat := (a - b) + (b - a)
def InFactorDiff (n d : Nat) : Prop := ∃ a b : Nat, n = a * b ∧ d = absDiffNat a b
theorem factorDiff_zero_univ_knockout (d : Nat) : InFactorDiff 0 d :=
  ⟨d, 0, by simp, by simp [absDiffNat]⟩

theorem mem_factorDiff_iff_discriminant_sq {n d : Nat} (hn : 1 ≤ n) :
    InFactorDiff n d ↔ ∃ s : Nat, d * d + 4 * n = s * s := by
  constructor
  · rintro ⟨a, b, rfl, hd⟩; refine ⟨a + b, ?_⟩
    by_cases hle : a ≤ b
    · obtain ⟨t, rfl⟩ : ∃ t, b = a + t := ⟨b - a, by omega⟩
      have hdt : d = t := by simp [absDiffNat] at hd; omega
      subst hdt
      have h1 : d * d + 4 * (a * (a + d)) = 4 * (a * a) + 4 * (a * d) + d * d := by simp only [Nat.mul_add]; omega
      have h2 : (a + (a + d)) * (a + (a + d)) = 4 * (a * a) + 4 * (a * d) + d * d := by
        rw [show a + (a + d) = 2 * a + d by omega]; simp only [Nat.add_mul, Nat.mul_add]; rw [Nat.mul_comm d (2 * a)]
        have haa : (2 * a) * (2 * a) = 4 * (a * a) := by ac_rfl
        have had : 2 * a * d + 2 * a * d = 4 * (a * d) := by rw [Nat.mul_assoc 2 a d]; omega
        omega
      omega
    · obtain ⟨t, rfl⟩ : ∃ t, a = b + t := ⟨a - b, by omega⟩
      have hdt : d = t := by simp [absDiffNat] at hd; omega
      subst hdt
      have h1 : d * d + 4 * ((b + d) * b) = 4 * (b * b) + 4 * (b * d) + d * d := by
        simp only [Nat.add_mul, Nat.mul_add]; rw [Nat.mul_comm d b]; omega
      have h2 : ((b + d) + b) * ((b + d) + b) = 4 * (b * b) + 4 * (b * d) + d * d := by
        rw [show (b + d) + b = 2 * b + d by omega]; simp only [Nat.add_mul, Nat.mul_add]; rw [Nat.mul_comm d (2 * b)]
        have hbb : (2 * b) * (2 * b) = 4 * (b * b) := by ac_rfl
        have hbd : 2 * b * d + 2 * b * d = 4 * (b * d) := by rw [Nat.mul_assoc 2 b d]; omega
        omega
      omega
  · rintro ⟨s, hs⟩
    have hlt : d < s := by
      by_cases hge : s ≤ d; · have hsq : s * s ≤ d * d := Nat.mul_le_mul hge hge; omega
      · omega
    have heven : (s - d) % 2 = 0 := by
      by_cases hodd : (s - d) % 2 = 1
      · obtain ⟨q, hq⟩ : ∃ q, s = d + 2 * q + 1 := ⟨(s - d) / 2, by omega⟩
        subst hq
        have hexp : (d + 2 * q + 1) * (d + 2 * q + 1) = d * d + 2 * (2 * (d * q) + d + 2 * (q * q) + 2 * q) + 1 := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; rw [Nat.mul_comm (2 * q) d]
          have hqq : (2 * q) * (2 * q) = 4 * (q * q) := by ac_rfl
          have hqd : d * (2 * q) = 2 * (d * q) := by ac_rfl
          omega
        omega
      · omega
    let b := (s - d) / 2; have hs_eq : s = 2 * b + d := by dsimp [b]; omega
    refine ⟨b + d, b, ?_, by simp [absDiffNat]⟩; rw [hs_eq] at hs
    have hexp : (2 * b + d) * (2 * b + d) = d * d + 4 * ((b + d) * b) := by
      simp only [Nat.add_mul, Nat.mul_add]
      have hbb : 2 * b * (2 * b) = 4 * (b * b) := by ac_rfl
      have hbd1 : 2 * b * d = 2 * (b * d) := by ac_rfl
      have hbd2 : d * (2 * b) = 2 * (b * d) := by ac_rfl
      have hbd3 : d * b = b * d := Nat.mul_comm d b
      omega
    omega

theorem erdos885_k2_k3_square_grids :
    (InFactorDiff 12 1 ∧ InFactorDiff 12 11 ∧ InFactorDiff 42 1 ∧ InFactorDiff 42 11) ∧
    (InFactorDiff 1936 0 ∧ InFactorDiff 1936 105 ∧ InFactorDiff 1936 480 ∧
     InFactorDiff 4900 0 ∧ InFactorDiff 4900 105 ∧ InFactorDiff 4900 480) :=
  ⟨⟨⟨4, 3, rfl, rfl⟩, ⟨12, 1, rfl, rfl⟩, ⟨7, 6, rfl, rfl⟩, ⟨14, 3, rfl, rfl⟩⟩,
   ⟨⟨44, 44, rfl, rfl⟩, ⟨121, 16, rfl, rfl⟩, ⟨484, 4, rfl, rfl⟩,
    ⟨70, 70, rfl, rfl⟩, ⟨140, 35, rfl, rfl⟩, ⟨490, 10, rfl, rfl⟩⟩⟩

def gridPos (a b : Nat) : Nat := 250 * (a + b) + 5 * (a * (a - 1) / 2 + b * (b - 1) / 2)
def gridNeg (a b : Nat) : Nat := 250 + 104 * (a * b)

theorem erdos885_finite_place_coincidence_surplus {a b : Nat}
    (ha : a ≤ 3) (hb : b ≤ 5) (hns : 2 ≤ a + b) :
    (a = 1 ∧ b = 1 → gridPos a b = gridNeg a b + 146) ∧
    (¬ (a = 1 ∧ b = 1) → gridNeg a b + 255 ≤ gridPos a b) := by
  constructor
  · rintro ⟨rfl, rfl⟩; rfl
  · intro hne
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp only [gridPos, gridNeg] <;> omega

theorem erdos885_two_fixed_anchors_collapse_knockout_and_vojta_squeeze :
    gridPos 4 5 = gridNeg 4 5 ∧
    (∀ H L : Nat, 0 < L → 5000 * L ≤ H → ¬ (20 * H ≤ 7 * H + 50400 * L)) :=
  ⟨rfl, fun _ _ _ _ _ => by omega⟩

theorem fin_inj_le : ∀ {m r : Nat} (f : Fin m → Fin r), (∀ i j, f i = f j → i = j) → m ≤ r
  | 0, _, _, _ => Nat.zero_le _
  | _ + 1, 0, f, _ => Fin.elim0 (f ⟨0, by omega⟩)
  | m + 1, r + 1, f, hinj => by
    let g : Fin m → Fin r := fun i =>
      if h : (f ⟨i.1, by omega⟩).1 < r then ⟨(f ⟨i.1, by omega⟩).1, h⟩
      else ⟨(f ⟨m, by omega⟩).1, by
        have hne : f ⟨m, by omega⟩ ≠ f ⟨i.1, by omega⟩ := fun e => by
          have hi := hinj ⟨m, by omega⟩ ⟨i.1, by omega⟩ e; injection hi with hv; omega
        have hlt1 := (f ⟨m, by omega⟩).2; have hlt2 := (f ⟨i.1, by omega⟩).2
        by_cases heq : (f ⟨m, by omega⟩).1 = r
        · exfalso; apply hne; apply Fin.ext; omega
        · omega⟩
    have hginj : ∀ i j : Fin m, g i = g j → i = j := by
      intro i j he; dsimp [g] at he
      by_cases hi : (f ⟨i.1, by omega⟩).1 < r <;> by_cases hj : (f ⟨j.1, by omega⟩).1 < r <;> simp [hi, hj] at he
      · have hij := hinj _ _ (Fin.ext he); injection hij with hv; exact Fin.ext hv
      · exfalso; have him := hinj _ _ (Fin.ext he); injection him with hv; have := i.2; omega
      · exfalso; have hjm := hinj _ _ (Fin.ext he); injection hjm with hv; have := j.2; omega
      · have h1 := (f ⟨i.1, by omega⟩).2; have h2 := (f ⟨j.1, by omega⟩).2
        have hf : f ⟨i.1, by omega⟩ = f ⟨j.1, by omega⟩ := Fin.ext (by omega)
        have hij := hinj _ _ hf; injection hij with hv; exact Fin.ext hv
    exact Nat.succ_le_succ (fin_inj_le g hginj)

theorem chiba_428_prime_shift_density_cap_self_healing {n m r : Nat}
    (A : Fin m → Nat) (P : Fin r → Nat) (hA_lt : ∀ i, A i < n) (hA_inj : ∀ i j, A i = A j → i = j)
    (hshift : Fin m → Fin r) (hspec : ∀ i, n - A i = P (hshift i)) : m ≤ r := by
  refine fin_inj_le hshift (fun i j he => hA_inj i j ?_)
  have h1 := hspec i; have h2 := hspec j; rw [he] at h1; have l1 := hA_lt i; have l2 := hA_lt j; omega

def shiftProd : Nat → Nat → Nat | 0, _ => 1 | k + 1, m => m * shiftProd k (m + 1)

theorem shiftProd_succ_right : ∀ k x, shiftProd (k + 1) x = shiftProd k x * (x + k)
  | 0, _ => by simp [shiftProd]
  | k + 1, x => by
    change x * shiftProd (k + 1) (x + 1) = (x * shiftProd k (x + 1)) * (x + (k + 1))
    rw [shiftProd_succ_right k (x + 1), Nat.mul_assoc, show x + 1 + k = x + (k + 1) by omega]

theorem erdos394_n20_k12_coprime_collapse_knockout {M : Nat}
    (hcop : ∀ P, M ∣ 28669 * P → M ∣ P) (h12_ok : M ∣ shiftProd 12 28669)
    (h12_min : ∀ m, 1 ≤ m → m < 28669 → ¬ (M ∣ shiftProd 12 m)) (h11_no_same : ¬ (M ∣ shiftProd 11 28669)) :
    (∀ p, p ∈ [2, 3, 5, 7, 11, 13, 17, 19] → 28669 % p ≠ 0) ∧
    (M ∣ shiftProd 11 28670) ∧ (∀ m, 1 ≤ m → m < 28670 → ¬ (M ∣ shiftProd 11 m)) := by
  have hprimes : ∀ p, p ∈ [2, 3, 5, 7, 11, 13, 17, 19] → 28669 % p ≠ 0 := by
    intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  refine ⟨hprimes, hcop _ h12_ok, fun m hm1 hmlt h11 => ?_⟩
  by_cases heq : m = 28669
  · subst heq; exact h11_no_same h11
  · obtain ⟨q, hq⟩ := h11
    exact h12_min m hm1 (by omega) ⟨q * (m + 11), by rw [shiftProd_succ_right 11 m, hq, Nat.mul_assoc]⟩
end Erdos885And394N20Core
