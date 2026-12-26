import KolL.Ifade2
import KolL.T31

namespace KolL

private theorem not_mul_eq_succ_mul (h t q : Nat) (hh : 2 ≤ h) :
    (4 * h) * q ≠ 4 * (h * t + h - 1) + 8 := by
  intro heq
  have h1 : 1 ≤ h * t + h := by omega
  have hrew : 4 * (h * t + h - 1) + 8 = 4 * (h * (t + 1) + 1) := by
    rw [Nat.mul_add h t 1]
    omega
  rw [hrew, Nat.mul_assoc 4 h q] at heq
  have hhq : h * q = h * (t + 1) + 1 := by omega
  if hle : q ≤ t + 1 then
    have hm : h * q ≤ h * (t + 1) := Nat.mul_le_mul_left h hle
    omega
  else
    have hge : t + 1 + 1 ≤ q := by omega
    have hm : h * (t + 1 + 1) ≤ h * q := Nat.mul_le_mul_left h hge
    rw [Nat.mul_add h (t + 1) 1, Nat.mul_one] at hm
    omega

/-- Sonuç 3.2 (m = 0): k = 4h ≥ 8, n = ht + h − 1 için G_n = D ⊗ Q^n ⊗ D'de uzunluğu 4h'ye bölünen çevrim yok. -/
theorem T32 : Hedef_T32 := by
  intro h t l hh huz hl
  have hn : 1 ≤ h * t + h - 1 := by omega
  have hspec := (T31 (h * t + h - 1) l hn).mp huz
  have hdiv : (4 * h) * (l / (4 * h)) = l := by
    have hd := Nat.div_add_mod l (4 * h)
    omega
  rcases hspec with rfl | rfl | ⟨j, _, _, hjl⟩ | hlast
  · rw [Nat.mod_eq_of_lt (by omega)] at hl
    omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hl
    omega
  · rw [Nat.mul_assoc 4 h (l / (4 * h))] at hdiv
    rcases hjl with rfl | rfl <;> omega
  · rw [hlast] at hdiv
    exact not_mul_eq_succ_mul h t _ hh hdiv

end KolL
