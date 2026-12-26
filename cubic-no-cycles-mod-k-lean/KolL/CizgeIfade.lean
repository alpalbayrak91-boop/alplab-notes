/-
  KolL/CizgeIfade.lean — LA05 KİLİTLİ hedef önermeleri (Önerme 2.1′ eşliğinin üç parçalı ayrışımı).
    (i)   Hedef_LA05a : Açık çizge kurucusu, kübiklik/basitlik ve izinli parça gerçekleştirimi.
    (ii)  Hedef_LA05b : 2-kenar-kesimi yol–çevrim ayrışımı ve 6 taban 2-kutuplunun `(P, C)` sertifikası.
    (iii) Hedef_LA05c : Katlama uzunluk formülünün `KolL.Uzunluk` ile eşliği ve `M0` somut çizge köprüsü.
-/
import KolL.CizgeTanim

namespace KolL

/-- Parça (i): Açık çizge kurucusu (`zincirKur`) her geçerli kapak/atom dizisi için basit, kübik ve
    en az `K1.n + K2.n + genislik d` köşeli bir çizge üretir; altı taban 2-kutuplu geçerlidir ve
    `Izinli S1 S2 d` koşulunu sağlayan her soyut zincirin somut basit kübik gerçekleştirimi vardır. -/
def Hedef_LA05a : Prop :=
  (GecerliKapak somut_elmas ∧ GecerliKapak somut_S8 ∧ GecerliKapak somut_H1 ∧
   GecerliKapak somut_kap10 ∧ GecerliKapak somut_kap9a ∧ GecerliKapak somut_kap9b) ∧
  (∀ (K1 K2 : SomutKapak) (as : List SomutAtom),
    GecerliKapak K1 → GecerliKapak K2 → (∀ A : SomutAtom, A ∈ as → GecerliAtom A) →
    Basit (zincirKur K1 as K2) ∧ Kubik (zincirKur K1 as K2) ∧
    K1.g.n + K2.g.n + genislik (as.map SomutAtom.toAtom) ≤ (zincirKur K1 as K2).n) ∧
  (∀ (S1 S2 : Kapak) (d : List Atom),
    Izinli S1 S2 d →
    ∃ (K1 K2 : SomutKapak) (as : List SomutAtom),
      GecerliKapak K1 ∧ GecerliKapak K2 ∧ (∀ A : SomutAtom, A ∈ as → GecerliAtom A) ∧
      as.map SomutAtom.toAtom = d ∧
      Basit (zincirKur K1 as K2) ∧ Kubik (zincirKur K1 as K2) ∧
      genislik d + 8 ≤ (zincirKur K1 as K2).n)

/-- Parça (ii): Altı taban 2-kutuplunun açık çizgedeki basit yol ve basit çevrim tayfları kilitli
    `(P, C)` listelerine eşittir; `ekleAtom` 2-kenar-kesimi boyunca `imzaAdim` dönüşümünü korur;
    `halkaKapat` 2-köşe-bağlantılı bir çizge üretir ve basit çevrim tayfı `S1.C ∪ S2.C ∪ (S1.P + S2.P + 2)` olur. -/
def Hedef_LA05b_Govde : Prop :=
  (KapakImzaDogru somut_elmas elmas ∧ KapakImzaDogru somut_S8 S8_kapak ∧
   KapakImzaDogru somut_H1 H1 ∧ KapakImzaDogru somut_kap10 kap10 ∧
   KapakImzaDogru somut_kap9a kap9a ∧ KapakImzaDogru somut_kap9b kap9b) ∧
  (∀ (K : SomutKapak) (S : Kapak) (A : SomutAtom),
    KapakImzaDogru K S → TamAtom A →
    KapakImzaDogru (ekleAtom K A) (imzaAdim S A.toAtom)) ∧
  (∀ (K1 K2 : SomutKapak) (S1 S2 : Kapak),
    KapakImzaDogru K1 S1 → KapakImzaDogru K2 S2 →
    IkiBaglantili (halkaKapat K1 K2) ∧
    ∀ l : Nat, (∃ vs : List Nat, BasitCevrim (halkaKapat K1 K2) vs ∧ vs.length = l) ↔
      (l ∈ S1.C ∨ l ∈ S2.C ∨ l ∈ ikiliToplam S1.P S2.P 2))

def Hedef_LA05b : Prop := Hedef_LA05a → Hedef_LA05b_Govde

/-- Parça (iii): Tümevarımlı `KatlaUzunluk` formülü kilitli 7 şıklı `KolL.Uzunluk` yüklemine iki yönlü denktir;
    Parça (i) ve Parça (ii) ile birleştiğinde her izinli `(S1, S2, d)` için tam çevrim tayfı `Uzunluk S1 S2 d` olan
    basit, kübik, 2-bağlantılı somut çizge verir. -/
def Hedef_LA05c : Prop :=
  (∀ (S1 S2 : Kapak) (d : List Atom) (l : Nat),
    KatlaUzunluk S1 S2 d l ↔ Uzunluk S1 S2 d l) ∧
  (Hedef_LA05a → Hedef_LA05b →
    ∀ (S1 S2 : Kapak) (d : List Atom),
      Izinli S1 S2 d →
      ∃ G : Cizge,
        Basit G ∧ Kubik G ∧ IkiBaglantili G ∧ genislik d + 8 ≤ G.n ∧
        ∀ l : Nat, (∃ vs : List Nat, BasitCevrim G vs ∧ vs.length = l) ↔ Uzunluk S1 S2 d l)

end KolL
