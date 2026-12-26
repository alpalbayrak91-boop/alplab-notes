/-
  KolL/Ifade.lean — KİLİTLİ ifadeler (ana oturum yazdı; işçi DEĞİŞTİRMEZ). Kaynak: LM_SORU_ANA.md §3.
  Her hedef adlandırılmış bir önermedir; işçi `theorem T3x : KolL.Hedef_T3x := ...` biçiminde ispatlar.
-/
import KolL.Tanim
namespace KolL

/-- Teorem 3.1: G_n = D ⊗ Q^n ⊗ D (Kollár–Sarnak çizgesi KS(n + 2)) çevrim uzunlukları:
    {3, 4} ∪ {4j + 2, 4j + 3 : 1 ≤ j ≤ n + 1} ∪ {4n + 8}. -/
def Hedef_T31 : Prop :=
  ∀ n l : Nat, 1 ≤ n →
    (Uzunluk elmas elmas (List.replicate n Q) l ↔
      (l = 3 ∨ l = 4 ∨ (∃ j : Nat, 1 ≤ j ∧ j ≤ n + 1 ∧ (l = 4 * j + 2 ∨ l = 4 * j + 3)) ∨ l = 4 * n + 8))

/-- Teorem 3.3: k = 4q + 3 ≥ 7. D ⊗ R (Q^{2q+1} R)^s ⊗ D çizgesinde uzunluğu k'ye bölünen çevrim yok. -/
def Hedef_T33 : Prop :=
  ∀ q s l : Nat, 1 ≤ q →
    Uzunluk elmas elmas (R :: tekrar s (List.replicate (2 * q + 1) Q ++ [R])) l → l % (4 * q + 3) ≠ 0

/-- Teorem 3.4: k = 4a + 2 ≥ 14. D ⊗ R (Q^a R)^s ⊗ D çizgesinde uzunluğu k'ye bölünen çevrim yok. -/
def Hedef_T34 : Prop :=
  ∀ a s l : Nat, 3 ≤ a →
    Uzunluk elmas elmas (R :: tekrar s (List.replicate a Q ++ [R])) l → l % (4 * a + 2) ≠ 0

/-- Teorem 3.5: k = 4q + 1 ≥ 13, π = Q^{q−1} R Q^{q−1} R Q R. D ⊗ Q^{q−3} R Q R π^s ⊗ D çizgesinde
    uzunluğu k'ye bölünen çevrim yok. -/
def Hedef_T35 : Prop :=
  ∀ q s l : Nat, 3 ≤ q →
    Uzunluk elmas elmas
      (List.replicate (q - 3) Q ++ [R, Q, R] ++
        tekrar s (List.replicate (q - 1) Q ++ [R] ++ List.replicate (q - 1) Q ++ [R, Q, R])) l →
    l % (4 * q + 1) ≠ 0

/-- Teorem 3.7 (k = 6): H_1 ⊗ (Q F(D))^s ⊗ D çizgesinde her çevrim uzunluğu mod 6'da 2, 3 ya da 4. -/
def Hedef_T37 : Prop :=
  ∀ s l : Nat, Uzunluk H1 elmas (tekrar s [Q, F [2, 3] [3, 4]]) l → (l % 6 = 2 ∨ l % 6 = 3 ∨ l % 6 = 4)

/-- Teorem 3.8 (k = 5): D ⊗ (Q F(S_8) Q)^s ⊗ D çizgesinde uzunluğu 5'e bölünen çevrim yok
    (S_8: P = {2, 6, 7}, C = {3, 4, 6, 7}). -/
def Hedef_T38 : Prop :=
  ∀ s l : Nat, Uzunluk elmas elmas (tekrar s [Q, F [2, 6, 7] [3, 4, 6, 7], Q]) l → l % 5 ≠ 0

end KolL
