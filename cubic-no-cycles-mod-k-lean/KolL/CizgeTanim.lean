/-
  KolL/CizgeTanim.lean — LA05 KİLİTLİ çizge kuramı tanımları (Mathlib'siz çekirdek Lean 4).
  Kaynak: LM_SORU_ANA.md §1–§2 (Önerme 2.1 ve 2.1′: kapaklı katı zincirlerin açık çizge kurucusu,
  basit yol / basit çevrim / 2-bağlantılılık yüklemleri ve tümevarımlı 2-kutuplu katlaması).
-/
import KolL.Ifade2

namespace KolL

/-- Sonlu yönsüz çizge: `0 .. n - 1` köşeleri üzerinde komşuluk bağıntısı. -/
structure Cizge where
  n : Nat
  adj : Nat → Nat → Bool

/-- Kenar listesinden basit çizge kurucusu (`u < n`, `v < n`, `u ≠ v` ve simetrik kapanış). -/
def kenarListesinden (n : Nat) (es : List (Nat × Nat)) : Cizge where
  n := n
  adj u v := decide (u < n ∧ v < n ∧ u ≠ v ∧ ((u, v) ∈ es ∨ (v, u) ∈ es))

/-- Basit çizge: ilmeksiz, simetrik ve `0 .. n - 1` dışındaki indislerde komşuluksuz. -/
def Basit (G : Cizge) : Prop :=
  (∀ u : Nat, G.adj u u = false) ∧
  (∀ u v : Nat, G.adj u v = G.adj v u) ∧
  (∀ u v : Nat, G.adj u v = true → u < G.n ∧ v < G.n)

/-- `0 .. m - 1` aralığındaki komşuların sayısı. -/
def komsuSay (adj : Nat → Nat → Bool) (u : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => (if adj u m then 1 else 0) + komsuSay adj u m

/-- Köşe derecesi. -/
def derece (G : Cizge) (u : Nat) : Nat := komsuSay G.adj u G.n

/-- Kübik (3-düzenli) çizge. -/
def Kubik (G : Cizge) : Prop :=
  ∀ u : Nat, u < G.n → derece G u = 3

/-- Düğüm dizisinde ardışık her çiftin komşu olması. -/
def ZincirKomsu (G : Cizge) : List Nat → Prop
  | [] => True
  | [_] => True
  | u :: v :: rest => G.adj u v = true ∧ ZincirKomsu G (v :: rest)

/-- `x`'ten `y`'ye basit yol (`uzunluk = vs.length - 1`). -/
def BasitYol (G : Cizge) (x y : Nat) (vs : List Nat) : Prop :=
  vs ≠ [] ∧ vs.head? = some x ∧ vs.getLast? = some y ∧ vs.Nodup ∧
  (∀ u : Nat, u ∈ vs → u < G.n) ∧ ZincirKomsu G vs

/-- Basit çevrim (`uzunluk = vs.length ≥ 3`). -/
def BasitCevrim (G : Cizge) (vs : List Nat) : Prop :=
  ∃ (u v w : Nat) (rest : List Nat),
    vs = u :: v :: w :: rest ∧ vs.Nodup ∧ (∀ z : Nat, z ∈ vs → z < G.n) ∧
    ZincirKomsu G vs ∧ G.adj ((v :: w :: rest).getLast (by simp)) u = true

/-- 2-köşe-bağlantılılık (`κ(G) ≥ 2`): en az 3 köşeli ve herhangi bir `z` silindiğinde kalan çizge bağlantılı. -/
def IkiBaglantili (G : Cizge) : Prop :=
  3 ≤ G.n ∧ ∀ z a b : Nat, a < G.n → b < G.n → a ≠ z → b ≠ z →
    ∃ vs : List Nat, BasitYol G a b vs ∧ z ∉ vs

/-- Somut 2-kutuplu (kapak): `g` çizgesi ve `x ≠ y` kutup köşeleri. -/
structure SomutKapak where
  g : Cizge
  x : Nat
  y : Nat

/-- Yapısal 2-kutuplu geçerliliği: basit çizge, `x ≠ y` kutupları 2 dereceli, diğer tüm köşeler 3 dereceli. -/
def GecerliKapak (K : SomutKapak) : Prop :=
  Basit K.g ∧ K.x < K.g.n ∧ K.y < K.g.n ∧ K.x ≠ K.y ∧
  derece K.g K.x = 2 ∧ derece K.g K.y = 2 ∧
  (∀ u : Nat, u < K.g.n → u ≠ K.x → u ≠ K.y → derece K.g u = 3)

/-- Sanal kök kenarının bir kez altbölünmesi (`x - n - y`): kutuplar komşu olduğunda da basit çizge kalır. -/
def kutupKapat (K : SomutKapak) : Cizge where
  n := K.g.n + 1
  adj u v :=
    if u < K.g.n ∧ v < K.g.n then K.g.adj u v
    else if u = K.g.n then decide (v = K.x ∨ v = K.y)
    else if v = K.g.n then decide (u = K.x ∨ u = K.y)
    else false

/-- Somut 2-kutuplunun `(P, C)` basit yol / basit çevrim tayfının `S : Kapak` imzasıyla tam eşliği. -/
def KapakImzaDogru (K : SomutKapak) (S : Kapak) : Prop :=
  GecerliKapak K ∧ IkiBaglantili (kutupKapat K) ∧
  (∀ p : Nat, (∃ vs : List Nat, BasitYol K.g K.x K.y vs ∧ vs.length = p + 1) ↔ p ∈ S.P) ∧
  (∀ c : Nat, (∃ vs : List Nat, BasitCevrim K.g vs ∧ vs.length = c) ↔ c ∈ S.C)

/-- `S_8 = GCXmd_ − (0,3)` kapağının soyut imzası (Teorem 3.8'in şişman basamak dolgusu). -/
def S8_kapak : Kapak := ⟨[2, 6, 7], [3, 4, 6, 7]⟩

/-- Altı taban 2-kutuplunun graph6 tanımlarından çıkarılmış açık kenar listeleri. -/
def somut_elmas : SomutKapak :=
  ⟨kenarListesinden 4 [(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], 0, 1⟩

def somut_S8 : SomutKapak :=
  ⟨kenarListesinden 8
    [(0, 6), (0, 7), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 7), (3, 6), (3, 7), (4, 5)],
   0, 3⟩

def somut_H1 : SomutKapak :=
  ⟨kenarListesinden 10
    [(0, 3), (0, 5), (0, 7), (1, 4), (1, 6), (1, 9), (2, 6), (2, 7),
     (3, 5), (3, 7), (4, 8), (4, 9), (5, 8), (6, 9)],
   2, 8⟩

def somut_kap10 : SomutKapak :=
  ⟨kenarListesinden 10
    [(0, 5), (0, 7), (1, 4), (1, 6), (1, 9), (2, 6), (2, 7), (2, 8),
     (3, 5), (3, 7), (4, 8), (4, 9), (5, 8), (6, 9)],
   0, 3⟩

def somut_kap9a : SomutKapak :=
  ⟨kenarListesinden 12
    [(0, 6), (0, 8), (1, 5), (1, 7), (1, 11), (2, 7), (2, 9), (2, 10),
     (3, 8), (3, 9), (3, 10), (4, 6), (4, 8), (5, 10), (5, 11), (6, 9), (7, 11)],
   0, 4⟩

def somut_kap9b : SomutKapak :=
  ⟨kenarListesinden 14
    [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (2, 10), (3, 8),
     (3, 11), (4, 10), (4, 12), (4, 13), (5, 11), (5, 12), (5, 13), (6, 11), (6, 12), (6, 13)],
   3, 10⟩

/-- İki ayrık çizge bloğunun `{x1 — n1 + x2, y1 — n1 + y2}` iki kenarlı dikişiyle yapıştırılması. -/
def ikiBlokYapistir (G1 G2 : Cizge) (x1 y1 x2 y2 : Nat) : Cizge where
  n := G1.n + G2.n
  adj u v :=
    if u < G1.n then
      if v < G1.n then G1.adj u v
      else if v < G1.n + G2.n then
        decide ((u = x1 ∧ v - G1.n = x2) ∨ (u = y1 ∧ v - G1.n = y2))
      else false
    else if u < G1.n + G2.n then
      if v < G1.n then
        decide ((v = x1 ∧ u - G1.n = x2) ∨ (v = y1 ∧ u - G1.n = y2))
      else if v < G1.n + G2.n then G2.adj (u - G1.n) (v - G1.n)
      else false
    else false

def bosIkiBlok : Cizge := ⟨2, fun _ _ => false⟩
def qBlok : Cizge := kenarListesinden 4 [(0, 2), (1, 3), (0, 3), (1, 2)]
def rBlok : Cizge := kenarListesinden 2 [(0, 1)]
def fBlok (Kf : SomutKapak) : Cizge := ikiBlokYapistir bosIkiBlok Kf.g 0 1 Kf.x Kf.y

/-- Somut atom: `Q`, `R` ya da somut `K` 2-kutuplu dolgulu şişman basamak `F(K)`. -/
inductive SomutAtom where
  | sQ : SomutAtom
  | sR : SomutAtom
  | sF : SomutKapak → Kapak → SomutAtom

def SomutAtom.toAtom : SomutAtom → Atom
  | .sQ => Q
  | .sR => R
  | .sF _ S => F S.P S.C

def GecerliAtom : SomutAtom → Prop
  | .sQ => True
  | .sR => True
  | .sF K _ => GecerliKapak K

def TamAtom : SomutAtom → Prop
  | .sQ => True
  | .sR => True
  | .sF K S => KapakImzaDogru K S

/-- Sağ uçlara tek atom ekleyen 2-kutuplu işlemleri (`Qx'`, `Rx'`, `Fx'`). -/
def ekleQ (K : SomutKapak) : SomutKapak :=
  ⟨ikiBlokYapistir K.g qBlok K.x K.y 0 1, K.g.n + 2, K.g.n + 3⟩

def ekleR (K : SomutKapak) : SomutKapak :=
  ⟨ikiBlokYapistir K.g rBlok K.x K.y 0 1, K.g.n, K.g.n + 1⟩

def ekleF (K Kf : SomutKapak) : SomutKapak :=
  ⟨ikiBlokYapistir K.g (fBlok Kf) K.x K.y 0 1, K.g.n, K.g.n + 1⟩

def ekleAtom (K : SomutKapak) : SomutAtom → SomutKapak
  | .sQ => ekleQ K
  | .sR => ekleR K
  | .sF Kf _ => ekleF K Kf

/-- Sol kapak üzerine atom dizisinin soldan sağa katlanması (`S1 ⊗ A_1 ⋯ A_m` 2-kutuplusu). -/
def zincirKatla : SomutKapak → List SomutAtom → SomutKapak
  | K, [] => K
  | K, A :: rest => zincirKatla (ekleAtom K A) rest

/-- İki 2-kutuplunun son dikişle kapatılması (`RING(K1, K2)`). -/
def halkaKapat (K1 K2 : SomutKapak) : Cizge :=
  ikiBlokYapistir K1.g K2.g K1.x K1.y K2.x K2.y

/-- Kapaklı katı zincirin açık çizgesi: `G = K1 ⊗ A_1 ⋯ A_m ⊗ K2` (`m = 0` atomsuz dikiş dahil). -/
def zincirKur (K1 : SomutKapak) (as : List SomutAtom) (K2 : SomutKapak) : Cizge :=
  halkaKapat (zincirKatla K1 as) K2

/-- İki doğal sayı listesinin sabit kaydırmalı toplam listesi `{x + y + c : x ∈ xs, y ∈ ys}`. -/
def ikiliToplam : List Nat → List Nat → Nat → List Nat
  | [], _, _ => []
  | x :: xs, ys, c => ys.map (fun y => x + y + c) ++ ikiliToplam xs ys c

/-- Tek atom eklendiğinde `(P, C)` imzasının dönüşümü:
    `P' = κ(a) ∪ (P + w(a))`, `C' = C ∪ ic(a) ∪ (P + κ(a) + 2)`. -/
def imzaAdim (S : Kapak) (a : Atom) : Kapak where
  P := a.kappa ++ S.P.map (· + a.w)
  C := S.C ++ a.ic ++ ikiliToplam S.P a.kappa 2

def imzaKatla : Kapak → List Atom → Kapak
  | S, [] => S
  | S, a :: rest => imzaKatla (imzaAdim S a) rest

/-- Katlanmış 2-kutuplu imzasının sağ kapakla kapatılmasından çıkan çevrim uzunluğu yüklemi. -/
def KatlaUzunluk (S1 S2 : Kapak) (d : List Atom) (l : Nat) : Prop :=
  l ∈ (imzaKatla S1 d).C ∨ l ∈ S2.C ∨ l ∈ ikiliToplam (imzaKatla S1 d).P S2.P 2

end KolL
