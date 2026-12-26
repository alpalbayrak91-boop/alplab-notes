/-
  KolL/Ifade2.lean — KİLİTLİ ifadeler, ikinci dosya (ana oturum yazdı; işçi DEĞİŞTİRMEZ). Kaynak: LM_SORU_ANA.md §3 (Sonuç 3.2, 3.6, 3.9).
  Kalan modüller (4 | k; k = 9; k = 10) ve birleşik sonuç: her k ≥ 5 için, uzunluk listesinde k'nin katı bulunmayan keyfî geniş zincirler.
-/
import KolL.Ifade
namespace KolL

/-- k = 10 tanığının sağ kapağı: 10 köşeli ICQRD_kQ_ çizgesi eksi (0,3) kenarı. -/
def kap10 : Kapak := ⟨[2, 5, 8, 9], [3, 4, 5, 6, 8, 9]⟩
/-- k = 9 tanığının sol kapağı: 12 köşeli K?`CRAWK`gGg çizgesi eksi (0,4) kenarı. -/
def kap9a : Kapak := ⟨[2, 5, 7, 10, 11], [3, 4, 5, 6, 7, 8, 10, 11]⟩
/-- k = 9 tanığının sağ kapağı: 14 köşeli M???FBOw@oAoB_B_? çizgesi eksi (3,10) kenarı. -/
def kap9b : Kapak := ⟨[5, 7], [4, 6, 10, 12, 14]⟩

/-- Sonuç 3.2'nin m = 0 hâli: k = 4h ≥ 8, n = ht + h − 1 için G_n = D ⊗ Q^n ⊗ D'de uzunluğu k'ye bölünen çevrim yok. -/
def Hedef_T32 : Prop :=
  ∀ h t l : Nat, 2 ≤ h → Uzunluk elmas elmas (List.replicate (h * t + h - 1) Q) l → l % (4 * h) ≠ 0

/-- k = 10: D ⊗ R (Q Q R)^s ⊗ kap10. -/
def Hedef_K10 : Prop :=
  ∀ s l : Nat, Uzunluk elmas kap10 (R :: tekrar s [Q, Q, R]) l → l % 10 ≠ 0

/-- k = 9: kap9a ⊗ R Q R Q R ((Q R)^3)^s ⊗ kap9b. -/
def Hedef_K9 : Prop :=
  ∀ s l : Nat, Uzunluk kap9a kap9b ([R, Q, R, Q, R] ++ tekrar s [Q, R, Q, R, Q, R]) l → l % 9 ≠ 0

/-- İzinli parçalar: notta gerçek çizgelerle verilen kapaklar ve atomlar. -/
def Izinli (S1 S2 : Kapak) (d : List Atom) : Prop :=
  (S1 = elmas ∨ S1 = H1 ∨ S1 = kap9a) ∧ (S2 = elmas ∨ S2 = kap10 ∨ S2 = kap9b) ∧
  ∀ a : Atom, a ∈ d → (a = Q ∨ a = R ∨ a = F [2, 3] [3, 4] ∨ a = F [2, 6, 7] [3, 4, 6, 7])

/-- Sonuç 3.9'un olumsuz yarısının aritmetiği: her k ≥ 5 ve her N için, izinli parçalardan kurulmuş, genişliği en az N olan
    ve uzunluk listesinde k'nin katı bulunmayan bir kapaklı zincir vardır. -/
def Hedef_M0 : Prop :=
  ∀ k N : Nat, 5 ≤ k →
    ∃ (S1 S2 : Kapak) (d : List Atom), Izinli S1 S2 d ∧ N ≤ genislik d ∧ ∀ l : Nat, Uzunluk S1 S2 d l → l % k ≠ 0

end KolL
