/-
  KolL/Tanim.lean — KİLİTLİ tanımlar (ana oturum yazdı; işçi DEĞİŞTİRMEZ).
  Kaynak: LM_SORU_ANA.md §1–§2 (kapaklı katı zincirler; Önerme 2.1 ve 2.1′). Mathlib gerekmez.

  Bir zincir, atomların listesidir. Her atomun genişliği `w`, "dönüş katkıları" `kappa` (çevrimin o atomda dönerek
  kapanması hâlinde atomun içinde kullandığı kenar sayısı) ve atomun kendi içindeki çevrimlerin uzunlukları `ic` vardır.
  İki uca birer 2-kutuplu kapak takılır: `P` uçlar arası yol uzunlukları, `C` kapağın içindeki çevrim uzunlukları.
  `Uzunluk S1 S2 d l`: "S1 ⊗ d ⊗ S2 çizgesinde l uzunlukta çevrim vardır" ifadesinin Önerme 2.1′'e göre açılımı.
  (Önerme 2.1′'in kendisi, yani bu listenin çizgedeki çevrim uzunluklarıyla aynı olduğu, burada biçimselleştirilmemiştir;
   9 açık çizgede kaba kuvvetle birebir karşılaştırıldı: LA02_KOLL/kolL_ikiz.py.)
-/
namespace KolL

structure Atom where
  w : Nat
  kappa : List Nat
  ic : List Nat

/-- K_{2,2} atomu: genişlik 4, dönüş 2, kendi 4-çevrimi. -/
def Q : Atom := ⟨4, [2], [4]⟩
/-- Basamak atomu: genişlik 2, dönüş 1 (basamağın kendisi), iç çevrim yok. -/
def R : Atom := ⟨2, [1], []⟩
/-- Şişman basamak F(S): basamağın yerine S 2-kutuplusu (yol uzunlukları P, çevrim uzunlukları C); dönüş p + 2. -/
def F (P C : List Nat) : Atom := ⟨2, P.map (· + 2), C⟩

structure Kapak where
  P : List Nat
  C : List Nat

/-- D = K4 − e. -/
def elmas : Kapak := ⟨[2, 3], [3, 4]⟩
/-- H_1: iki elmasın koşut bağlanması (10 köşe; graph6 ICQRD_kQ_ eksi (2,8)). -/
def H1 : Kapak := ⟨[4, 5], [3, 4, 8, 9, 10]⟩

/-- Zincirin toplam genişliği. -/
def genislik (d : List Atom) : Nat := (d.map Atom.w).sum

/-- Önerme 2.1′: S1 ⊗ d ⊗ S2'nin çevrim uzunlukları.
    (1) zincir içi: a ve b atomlarında dönen çevrim; aradaki atomlar düz geçilir (her biri genişliği kadar katkı verir).
    (2) atomun kendi içindeki çevrim.  (3) sol kapaktan a atomuna.  (4) a atomundan sağ kapağa.
    (5) iki kapak arasında tam geçiş.  (6), (7) kapakların kendi çevrimleri. -/
def Uzunluk (S1 S2 : Kapak) (d : List Atom) (l : Nat) : Prop :=
  (∃ (pre : List Atom) (a : Atom) (mid : List Atom) (b : Atom) (post : List Atom) (ka kb : Nat),
      d = pre ++ a :: (mid ++ b :: post) ∧ ka ∈ a.kappa ∧ kb ∈ b.kappa ∧ l = 2 + ka + kb + genislik mid)
  ∨ (∃ a : Atom, a ∈ d ∧ l ∈ a.ic)
  ∨ (∃ (pre : List Atom) (a : Atom) (post : List Atom) (k p : Nat),
      d = pre ++ a :: post ∧ k ∈ a.kappa ∧ p ∈ S1.P ∧ l = p + 2 + genislik pre + k)
  ∨ (∃ (pre : List Atom) (a : Atom) (post : List Atom) (k p : Nat),
      d = pre ++ a :: post ∧ k ∈ a.kappa ∧ p ∈ S2.P ∧ l = p + 2 + genislik post + k)
  ∨ (∃ p p' : Nat, p ∈ S1.P ∧ p' ∈ S2.P ∧ l = p + p' + genislik d + 2)
  ∨ l ∈ S1.C ∨ l ∈ S2.C

/-- d deseninin s kez yinelenmesi. -/
def tekrar : Nat → List Atom → List Atom
  | 0, _ => []
  | s + 1, d => d ++ tekrar s d

end KolL
