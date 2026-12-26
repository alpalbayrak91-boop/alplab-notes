import KolL.CizgeIfade

namespace KolL

namespace LA05b_Ic

/-- İki ayrık çizge bloğunun iki kenarlı dikişle yapıştırılmasının önkoşulu. -/
def KesimKosul (G1 G2 : Cizge) (x1 y1 x2 y2 : Nat) : Prop :=
  Basit G1 ∧ Basit G2 ∧
  x1 < G1.n ∧ y1 < G1.n ∧ x1 ≠ y1 ∧
  x2 < G2.n ∧ y2 < G2.n ∧ x2 ≠ y2

/-- 2-kutuplunun içsel 2-bağlantılılık ölçütü (`IkiBaglantili (kutupKapat K)` ile denk):
    (1) `x` ile `y` arasında yol vardır; (2) herhangi bir `z` silindiğinde kalan her `u ≠ z`
    köşesinden `z`'ye eşit olmayan bir kutup köşesine (`x` ya da `y`) `z`'siz basit yol vardır. -/
def KutupIkiBaglantili (K : SomutKapak) : Prop :=
  (∃ vs : List Nat, BasitYol K.g K.x K.y vs) ∧
  (∀ z u : Nat, u < K.g.n → u ≠ z →
    ∃ t : Nat, (t = K.x ∨ t = K.y) ∧ t ≠ z ∧
      ∃ vs : List Nat, BasitYol K.g u t vs ∧ z ∉ vs)

/-- `LA05a` içinde halihazırda kanıtlanmış yapısal basitlik/derece korunum lemmaları. -/
structure DereceYardimci : Prop where
  bosIkiBlok_basit : Basit bosIkiBlok
  qBlok_basit : Basit qBlok
  rBlok_basit : Basit rBlok
  ikiBlokYapistir_basit :
    ∀ {G1 G2 : Cizge} {x1 y1 x2 y2 : Nat},
      Basit G1 → Basit G2 → Basit (ikiBlokYapistir G1 G2 x1 y1 x2 y2)
  fBlok_basit :
    ∀ {Kf : SomutKapak}, GecerliKapak Kf → Basit (fBlok Kf)
  ekleAtom_gecerli :
    ∀ {K : SomutKapak} {A : SomutAtom},
      GecerliKapak K → GecerliAtom A → GecerliKapak (ekleAtom K A)

/-- LA05b-1, LA05b-2 ve LA05b-3'ün ortak kullandığı 2-kenar-kesimi çekirdek lemmaları. -/
structure KesimCekirdek : Prop where
  /-- Basit çizgide basit yolun tersi de basit yoldur. -/
  basitYol_ters :
    ∀ (G : Cizge) (x y : Nat) (vs : List Nat),
      Basit G → BasitYol G x y vs → BasitYol G y x vs.reverse
  /-- `z`'den kaçınan iki basit yolun birleşiminden `z`'den kaçınan basit yol çıkar (döngü silme). -/
  basitYol_birlestir :
    ∀ (G : Cizge) (a b c z : Nat) (p1 p2 : List Nat),
      Basit G →
      BasitYol G a b p1 → z ∉ p1 →
      BasitYol G b c p2 → z ∉ p2 →
      ∃ p : List Nat, BasitYol G a c p ∧ z ∉ p
  /-- Altbölünmüş kök kapanışının 2-köşe-bağlantılılığı `KutupIkiBaglantili` ölçütüne denktir. -/
  kutupIkiBaglantili_iff :
    ∀ K : SomutKapak,
      Basit K.g → K.x < K.g.n → K.y < K.g.n → K.x ≠ K.y →
      (IkiBaglantili (kutupKapat K) ↔ KutupIkiBaglantili K)
  /-- İki 2-bağlantılı 2-kutuplunun `halkaKapat` dikişi 2-köşe-bağlantılı çizge üretir. -/
  halkaKapat_ikiBaglantili :
    ∀ K1 K2 : SomutKapak,
      KesimKosul K1.g K2.g K1.x K1.y K2.x K2.y →
      KutupIkiBaglantili K1 → KutupIkiBaglantili K2 →
      IkiBaglantili (halkaKapat K1 K2)
  /-- 2-kenar-kesimi boyunca basit çevrim ayrışımı: sol blok çevrimi, sağ blok çevrimi ya da
      sol `x1–y1` yolu + sağ `x2–y2` yolu (köşe sayıları toplamı `p1.length + p2.length`). -/
  ikiBlokYapistir_cevrim_iff :
    ∀ (G1 G2 : Cizge) (x1 y1 x2 y2 l : Nat),
      KesimKosul G1 G2 x1 y1 x2 y2 →
      ((∃ vs : List Nat, BasitCevrim (ikiBlokYapistir G1 G2 x1 y1 x2 y2) vs ∧ vs.length = l) ↔
        (∃ vs1 : List Nat, BasitCevrim G1 vs1 ∧ vs1.length = l) ∨
        (∃ vs2 : List Nat, BasitCevrim G2 vs2 ∧ vs2.length = l) ∨
        (∃ (p1 p2 : List Nat), BasitYol G1 x1 y1 p1 ∧ BasitYol G2 x2 y2 p2 ∧
          l = p1.length + p2.length))
  /-- Sağ bloktaki iki farklı `G1.n + a2` ve `G1.n + b2` köşesi arasındaki basit yolların ayrışımı. -/
  ikiBlokYapistir_sagYol_iff :
    ∀ (G1 G2 : Cizge) (x1 y1 x2 y2 a2 b2 m : Nat),
      KesimKosul G1 G2 x1 y1 x2 y2 →
      a2 < G2.n → b2 < G2.n → a2 ≠ b2 →
      ((∃ vs : List Nat,
          BasitYol (ikiBlokYapistir G1 G2 x1 y1 x2 y2) (G1.n + a2) (G1.n + b2) vs ∧ vs.length = m) ↔
        (∃ vs2 : List Nat, BasitYol G2 a2 b2 vs2 ∧ vs2.length = m) ∨
        (∃ (p1 ps pe : List Nat),
          BasitYol G1 x1 y1 p1 ∧
          ((BasitYol G2 a2 x2 ps ∧ BasitYol G2 y2 b2 pe) ∨
           (BasitYol G2 a2 y2 ps ∧ BasitYol G2 x2 b2 pe)) ∧
          (∀ v : Nat, v ∈ ps → v ∉ pe) ∧
          m = ps.length + p1.length + pe.length))
  /-- Sol bloktaki iki farklı `a1` ve `b1` köşesi arasındaki basit yolların ayrışımı (`fBlok` için). -/
  ikiBlokYapistir_solYol_iff :
    ∀ (G1 G2 : Cizge) (x1 y1 x2 y2 a1 b1 m : Nat),
      KesimKosul G1 G2 x1 y1 x2 y2 →
      a1 < G1.n → b1 < G1.n → a1 ≠ b1 →
      ((∃ vs : List Nat,
          BasitYol (ikiBlokYapistir G1 G2 x1 y1 x2 y2) a1 b1 vs ∧ vs.length = m) ↔
        (∃ vs1 : List Nat, BasitYol G1 a1 b1 vs1 ∧ vs1.length = m) ∨
        (∃ (p2 ps pe : List Nat),
          BasitYol G2 x2 y2 p2 ∧
          ((BasitYol G1 a1 x1 ps ∧ BasitYol G1 y1 b1 pe) ∨
           (BasitYol G1 a1 y1 ps ∧ BasitYol G1 x1 b1 pe)) ∧
          (∀ v : Nat, v ∈ ps → v ∉ pe) ∧
          m = ps.length + p2.length + pe.length))

/-- Paket (1) LA05b-1 hedefi: altı sonlu taban kapağın `KapakImzaDogru` sertifikaları. -/
def Hedef_LA05b1 : Prop :=
  Hedef_LA05a → KesimCekirdek →
    (KapakImzaDogru somut_elmas elmas ∧ KapakImzaDogru somut_S8 S8_kapak ∧
     KapakImzaDogru somut_H1 H1 ∧ KapakImzaDogru somut_kap10 kap10 ∧
     KapakImzaDogru somut_kap9a kap9a ∧ KapakImzaDogru somut_kap9b kap9b)

/-- Paket (2) LA05b-2 hedefi: ortak `KesimCekirdek` üzerinden `ekleAtom` yol–çevrim ayrışımı. -/
def Hedef_LA05b2 : Prop :=
  DereceYardimci → KesimCekirdek →
    ∀ (K : SomutKapak) (S : Kapak) (A : SomutAtom),
      KapakImzaDogru K S → TamAtom A →
      KapakImzaDogru (ekleAtom K A) (imzaAdim S A.toAtom)

/-- Paket (3) LA05b-3 hedefi: ortak `KesimCekirdek` üzerinden `halkaKapat` tayfı ve `IkiBaglantili`. -/
def Hedef_LA05b3 : Prop :=
  DereceYardimci → KesimCekirdek →
    ∀ (K1 K2 : SomutKapak) (S1 S2 : Kapak),
      KapakImzaDogru K1 S1 → KapakImzaDogru K2 S2 →
      IkiBaglantili (halkaKapat K1 K2) ∧
      ∀ l : Nat, (∃ vs : List Nat, BasitCevrim (halkaKapat K1 K2) vs ∧ vs.length = l) ↔
        (l ∈ S1.C ∨ l ∈ S2.C ∨ l ∈ ikiliToplam S1.P S2.P 2)

/-- Üç paketin ve ortak çekirdeğin `Hedef_LA05b` altında sıfır boşlukla birleştiği tip denetimi. -/
theorem birlestir_kontrat
    (hDY : DereceYardimci) (hKC : DereceYardimci → KesimCekirdek)
    (h1 : Hedef_LA05b1) (h2 : Hedef_LA05b2) (h3 : Hedef_LA05b3) :
    Hedef_LA05b :=
  fun ha =>
    let kc := hKC hDY
    ⟨h1 ha kc, h2 hDY kc, h3 hDY kc⟩

namespace DY
private theorem decide_iff_eq {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    decide P = decide Q := by
  by_cases hp : P
  · have hq : Q := h.mp hp
    simp [hp, hq]
  · have hq : ¬ Q := fun hq => hp (h.mpr hq)
    simp [hp, hq]

private theorem kenarListesinden_basit (n : Nat) (es : List (Nat × Nat)) :
    Basit (kenarListesinden n es) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u
    simp [kenarListesinden]
  · intro u v
    simp only [kenarListesinden]
    apply decide_iff_eq
    constructor
    · rintro ⟨hu, hv, hne, hm⟩
      exact ⟨hv, hu, Ne.symm hne, hm.symm⟩
    · rintro ⟨hv, hu, hne, hm⟩
      exact ⟨hu, hv, Ne.symm hne, hm.symm⟩
  · intro u v h
    simp only [kenarListesinden, decide_eq_true_eq] at h
    exact ⟨h.1, h.2.1⟩

private theorem komsuSay_congr {adj1 adj2 : Nat → Nat → Bool} {u1 u2 m : Nat}
    (h : ∀ i, i < m → adj1 u1 i = adj2 u2 i) :
    komsuSay adj1 u1 m = komsuSay adj2 u2 m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [komsuSay]
    rw [h m (by omega), ih (fun i hi => h i (by omega))]

private theorem komsuSay_add (adj : Nat → Nat → Bool) (u n1 n2 : Nat) :
    komsuSay adj u (n1 + n2) =
      komsuSay adj u n1 + komsuSay (fun w j => adj w (n1 + j)) u n2 := by
  induction n2 with
  | zero => simp [komsuSay]
  | succ k ih =>
    have hstep : n1 + (k + 1) = (n1 + k) + 1 := by omega
    rw [hstep]
    simp only [komsuSay]
    rw [ih]
    omega

private theorem komsuSay_sifir {adj : Nat → Nat → Bool} {u m : Nat}
    (h : ∀ i, i < m → adj u i = false) :
    komsuSay adj u m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [komsuSay]
    rw [h m (by omega), ih (fun i hi => h i (by omega))]
    simp

private theorem komsuSay_tek {adj : Nat → Nat → Bool} {u m t : Nat}
    (ht : t < m) (h : ∀ i, i < m → adj u i = decide (i = t)) :
    komsuSay adj u m = 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [komsuSay]
    if htm : t = m then
      subst htm
      rw [h t (by omega)]
      simp only [decide_true, ↓reduceIte]
      have hz : komsuSay adj u t = 0 := by
        apply komsuSay_sifir
        intro i hi
        rw [h i (by omega)]
        simp [Nat.ne_of_lt hi]
      rw [hz]
    else
      rw [h m (by omega)]
      have hne : m ≠ t := fun heq => htm heq.symm
      simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact ih (by omega) (fun i hi => h i (by omega))

private theorem ikiBlokYapistir_basit_p {G1 G2 : Cizge} {x1 y1 x2 y2 : Nat}
    (h1 : Basit G1) (h2 : Basit G2) :
    Basit (ikiBlokYapistir G1 G2 x1 y1 x2 y2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u
    simp only [ikiBlokYapistir]
    if hu1 : u < G1.n then
      simp [hu1, h1.1 u]
    else if hu2 : u < G1.n + G2.n then
      simp [hu1, hu2, h2.1 (u - G1.n)]
    else
      simp [hu1, hu2]
  · intro u v
    simp only [ikiBlokYapistir]
    if hu1 : u < G1.n then
      if hv1 : v < G1.n then
        simp [hu1, hv1, h1.2.1 u v]
      else if hv2 : v < G1.n + G2.n then
        simp [hu1, hv1, hv2]
      else
        simp [hu1, hv1, hv2]
    else if hu2 : u < G1.n + G2.n then
      if hv1 : v < G1.n then
        simp [hu1, hu2, hv1]
      else if hv2 : v < G1.n + G2.n then
        simp [hu1, hu2, hv1, hv2, h2.2.1 (u - G1.n) (v - G1.n)]
      else
        simp [hu1, hu2, hv1, hv2]
    else
      if hv1 : v < G1.n then
        simp [hu1, hu2, hv1]
      else if hv2 : v < G1.n + G2.n then
        simp [hu1, hu2, hv1, hv2]
      else
        simp [hu1, hu2, hv1, hv2]
  · intro u v hadj
    change u < G1.n + G2.n ∧ v < G1.n + G2.n
    simp only [ikiBlokYapistir] at hadj
    if hu1 : u < G1.n then
      if hv1 : v < G1.n then
        exact ⟨by omega, by omega⟩
      else if hv2 : v < G1.n + G2.n then
        exact ⟨by omega, hv2⟩
      else
        simp [hu1, hv1, hv2] at hadj
    else if hu2 : u < G1.n + G2.n then
      if hv1 : v < G1.n then
        exact ⟨hu2, by omega⟩
      else if hv2 : v < G1.n + G2.n then
        exact ⟨hu2, hv2⟩
      else
        simp [hu1, hu2, hv1, hv2] at hadj
    else
      simp [hu1, hu2] at hadj

private theorem ikiBlokYapistir_derece_sol {G1 G2 : Cizge} {x1 y1 x2 y2 u : Nat}
    (hu : u < G1.n) (hxy1 : x1 ≠ y1) (hx2 : x2 < G2.n) (hy2 : y2 < G2.n) :
    derece (ikiBlokYapistir G1 G2 x1 y1 x2 y2) u =
      derece G1 u + (if u = x1 ∨ u = y1 then 1 else 0) := by
  unfold derece
  have hn : (ikiBlokYapistir G1 G2 x1 y1 x2 y2).n = G1.n + G2.n := rfl
  rw [hn, komsuSay_add]
  have hsol : komsuSay (ikiBlokYapistir G1 G2 x1 y1 x2 y2).adj u G1.n = komsuSay G1.adj u G1.n := by
    apply komsuSay_congr
    intro i hi
    simp [ikiBlokYapistir, hu, hi]
  rw [hsol]
  if hux : u = x1 then
    subst hux
    have hne : u ≠ y1 := hxy1
    have hsag : komsuSay (fun w j => (ikiBlokYapistir G1 G2 u y1 x2 y2).adj w (G1.n + j)) u G2.n = 1 := by
      apply komsuSay_tek hx2
      intro j hj
      have hnot : ¬ G1.n + j < G1.n := by omega
      have hlt : G1.n + j < G1.n + G2.n := by omega
      have hsub : G1.n + j - G1.n = j := by omega
      simp [ikiBlokYapistir, hu, hnot, hlt, hsub, hne]
    simp [hsag]
  else if huy : u = y1 then
    subst huy
    have hsag : komsuSay (fun w j => (ikiBlokYapistir G1 G2 x1 u x2 y2).adj w (G1.n + j)) u G2.n = 1 := by
      apply komsuSay_tek hy2
      intro j hj
      have hnot : ¬ G1.n + j < G1.n := by omega
      have hlt : G1.n + j < G1.n + G2.n := by omega
      have hsub : G1.n + j - G1.n = j := by omega
      simp [ikiBlokYapistir, hu, hnot, hlt, hsub, hux]
    simp [hux, hsag]
  else
    have hsag : komsuSay (fun w j => (ikiBlokYapistir G1 G2 x1 y1 x2 y2).adj w (G1.n + j)) u G2.n = 0 := by
      apply komsuSay_sifir
      intro j hj
      have hnot : ¬ G1.n + j < G1.n := by omega
      have hlt : G1.n + j < G1.n + G2.n := by omega
      simp [ikiBlokYapistir, hu, hnot, hlt, hux, huy]
    simp [hux, huy, hsag]

private theorem ikiBlokYapistir_derece_sag {G1 G2 : Cizge} {x1 y1 x2 y2 j : Nat}
    (hj : j < G2.n) (hx1 : x1 < G1.n) (hy1 : y1 < G1.n) (hxy2 : x2 ≠ y2) :
    derece (ikiBlokYapistir G1 G2 x1 y1 x2 y2) (G1.n + j) =
      (if j = x2 ∨ j = y2 then 1 else 0) + derece G2 j := by
  unfold derece
  have h1 : (ikiBlokYapistir G1 G2 x1 y1 x2 y2).n = G1.n + G2.n := rfl
  rw [h1, komsuSay_add]
  have hu_not : ¬ G1.n + j < G1.n := by omega
  have hu_lt : G1.n + j < G1.n + G2.n := by omega
  have hu_sub : G1.n + j - G1.n = j := by omega
  have hsag : komsuSay (fun w i => (ikiBlokYapistir G1 G2 x1 y1 x2 y2).adj w (G1.n + i))
      (G1.n + j) G2.n = komsuSay G2.adj j G2.n := by
    apply komsuSay_congr
    intro i hi
    have hi_not : ¬ G1.n + i < G1.n := by omega
    have hi_lt : G1.n + i < G1.n + G2.n := by omega
    have hi_sub : G1.n + i - G1.n = i := by omega
    simp [ikiBlokYapistir, hu_not, hu_lt, hu_sub, hi_not, hi_lt, hi_sub]
  rw [hsag]
  if hjx : j = x2 then
    subst hjx
    have hsol : komsuSay (ikiBlokYapistir G1 G2 x1 y1 j y2).adj (G1.n + j) G1.n = 1 := by
      apply komsuSay_tek hx1
      intro v hv
      simp [ikiBlokYapistir, hu_not, hu_lt, hu_sub, hv, hxy2]
    simp [hsol]
  else if hjy : j = y2 then
    subst hjy
    have hsol : komsuSay (ikiBlokYapistir G1 G2 x1 y1 x2 j).adj (G1.n + j) G1.n = 1 := by
      apply komsuSay_tek hy1
      intro v hv
      simp [ikiBlokYapistir, hu_not, hu_lt, hu_sub, hv, hjx]
    simp [hjx, hsol]
  else
    have hsol : komsuSay (ikiBlokYapistir G1 G2 x1 y1 x2 y2).adj (G1.n + j) G1.n = 0 := by
      apply komsuSay_sifir
      intro v hv
      simp [ikiBlokYapistir, hu_not, hu_lt, hu_sub, hv, hjx, hjy]
    simp [hjx, hjy, hsol]

private theorem ekleQ_gecerli {K : SomutKapak} (h : GecerliKapak K) :
    GecerliKapak (ekleQ K) := by
  rcases h with ⟨hb, hx, hy, hxy, hdx, hdy, ho⟩
  have hqb : Basit qBlok := kenarListesinden_basit 4 _
  have hqd0 : derece qBlok 0 = 2 := rfl
  have hqd1 : derece qBlok 1 = 2 := rfl
  have hqd2 : derece qBlok 2 = 2 := rfl
  have hqd3 : derece qBlok 3 = 2 := rfl
  have hqn : qBlok.n = 4 := rfl
  refine ⟨ikiBlokYapistir_basit_p hb hqb, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change K.g.n + 2 < K.g.n + 4; omega
  · change K.g.n + 3 < K.g.n + 4; omega
  · change K.g.n + 2 ≠ K.g.n + 3; omega
  · unfold ekleQ
    rw [ikiBlokYapistir_derece_sag (by rw [hqn]; omega) hx hy (by omega)]
    simp [hqd2]
  · unfold ekleQ
    rw [ikiBlokYapistir_derece_sag (by rw [hqn]; omega) hx hy (by omega)]
    simp [hqd3]
  · intro u hu hux huy
    change u < K.g.n + 4 at hu
    change u ≠ K.g.n + 2 at hux
    change u ≠ K.g.n + 3 at huy
    unfold ekleQ
    if hu1 : u < K.g.n then
      rw [ikiBlokYapistir_derece_sol hu1 hxy (by rw [hqn]; omega) (by rw [hqn]; omega)]
      if h1 : u = K.x then subst h1; simp [hdx]
      else if h2 : u = K.y then subst h2; simp [h1, hdy]
      else simp [h1, h2, ho u hu1 h1 h2]
    else
      have hj : u - K.g.n = 0 ∨ u - K.g.n = 1 := by omega
      have hueq : u = K.g.n + (u - K.g.n) := by omega
      rw [hueq]
      rcases hj with hj0 | hj1
      · rw [hj0, ikiBlokYapistir_derece_sag (by rw [hqn]; omega) hx hy (by omega)]
        simp [hqd0]
      · rw [hj1, ikiBlokYapistir_derece_sag (by rw [hqn]; omega) hx hy (by omega)]
        simp [hqd1]

private theorem ekleR_gecerli {K : SomutKapak} (h : GecerliKapak K) :
    GecerliKapak (ekleR K) := by
  rcases h with ⟨hb, hx, hy, hxy, hdx, hdy, ho⟩
  have hrb : Basit rBlok := kenarListesinden_basit 2 _
  have hrd0 : derece rBlok 0 = 1 := rfl
  have hrd1 : derece rBlok 1 = 1 := rfl
  have hrn : rBlok.n = 2 := rfl
  refine ⟨ikiBlokYapistir_basit_p hb hrb, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change K.g.n < K.g.n + 2; omega
  · change K.g.n + 1 < K.g.n + 2; omega
  · change K.g.n ≠ K.g.n + 1; omega
  · unfold ekleR
    have h0 : K.g.n = K.g.n + 0 := by omega
    conv => lhs; arg 2; rw [h0]
    rw [ikiBlokYapistir_derece_sag (by rw [hrn]; omega) hx hy (by omega)]
    simp [hrd0]
  · unfold ekleR
    rw [ikiBlokYapistir_derece_sag (by rw [hrn]; omega) hx hy (by omega)]
    simp [hrd1]
  · intro u hu hux huy
    change u < K.g.n + 2 at hu
    change u ≠ K.g.n at hux
    change u ≠ K.g.n + 1 at huy
    have hu1 : u < K.g.n := by omega
    unfold ekleR
    rw [ikiBlokYapistir_derece_sol hu1 hxy (by rw [hrn]; omega) (by rw [hrn]; omega)]
    if h1 : u = K.x then subst h1; simp [hdx]
    else if h2 : u = K.y then subst h2; simp [h1, hdy]
    else simp [h1, h2, ho u hu1 h1 h2]

private theorem bosIkiBlok_basit_p : Basit bosIkiBlok := by
  refine ⟨fun _ => rfl, fun _ _ => rfl, ?_⟩
  intro u v h
  simp [bosIkiBlok] at h

private theorem fBlok_ozellik {Kf : SomutKapak} (hf : GecerliKapak Kf) :
    Basit (fBlok Kf) ∧ (fBlok Kf).n = 2 + Kf.g.n ∧
    derece (fBlok Kf) 0 = 1 ∧ derece (fBlok Kf) 1 = 1 ∧
    (∀ j, j < (fBlok Kf).n → j ≠ 0 → j ≠ 1 → derece (fBlok Kf) j = 3) := by
  rcases hf with ⟨hfb, hfx, hfy, hfxy, hfdx, hfdy, hfo⟩
  have hbn : bosIkiBlok.n = 2 := rfl
  have hbd0 : derece bosIkiBlok 0 = 0 := rfl
  have hbd1 : derece bosIkiBlok 1 = 0 := rfl
  refine ⟨ikiBlokYapistir_basit_p bosIkiBlok_basit_p hfb, rfl, ?_, ?_, ?_⟩
  · unfold fBlok
    rw [ikiBlokYapistir_derece_sol (by rw [hbn]; omega) (by omega) hfx hfy]
    simp [hbd0]
  · unfold fBlok
    rw [ikiBlokYapistir_derece_sol (by rw [hbn]; omega) (by omega) hfx hfy]
    simp [hbd1]
  · intro j hj hj0 hj1
    change j < 2 + Kf.g.n at hj
    have hw : j - 2 < Kf.g.n := by omega
    have hjeq : j = bosIkiBlok.n + (j - 2) := by rw [hbn]; omega
    rw [hjeq]
    unfold fBlok
    rw [ikiBlokYapistir_derece_sag hw (by rw [hbn]; omega) (by rw [hbn]; omega) hfxy]
    if hwx : j - 2 = Kf.x then
      rw [hwx]; simp [hfdx]
    else if hwy : j - 2 = Kf.y then
      rw [hwy]; simp [hfxy.symm, hfdy]
    else
      simp [hwx, hwy, hfo (j - 2) hw hwx hwy]

private theorem ekleF_gecerli {K Kf : SomutKapak}
    (h : GecerliKapak K) (hf : GecerliKapak Kf) :
    GecerliKapak (ekleF K Kf) := by
  rcases h with ⟨hb, hx, hy, hxy, hdx, hdy, ho⟩
  rcases fBlok_ozellik hf with ⟨hfb, hfn, hfd0, hfd1, hfo⟩
  refine ⟨ikiBlokYapistir_basit_p hb hfb, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change K.g.n < K.g.n + (fBlok Kf).n; omega
  · change K.g.n + 1 < K.g.n + (fBlok Kf).n; omega
  · change K.g.n ≠ K.g.n + 1; omega
  · unfold ekleF
    have h0 : K.g.n = K.g.n + 0 := by omega
    conv => lhs; arg 2; rw [h0]
    rw [ikiBlokYapistir_derece_sag (by omega) hx hy (by omega)]
    simp [hfd0]
  · unfold ekleF
    rw [ikiBlokYapistir_derece_sag (by omega) hx hy (by omega)]
    simp [hfd1]
  · intro u hu hux huy
    change u < K.g.n + (fBlok Kf).n at hu
    change u ≠ K.g.n at hux
    change u ≠ K.g.n + 1 at huy
    unfold ekleF
    if hu1 : u < K.g.n then
      rw [ikiBlokYapistir_derece_sol hu1 hxy (by omega) (by omega)]
      if h1 : u = K.x then subst h1; simp [hdx]
      else if h2 : u = K.y then subst h2; simp [h1, hdy]
      else simp [h1, h2, ho u hu1 h1 h2]
    else
      have hj : u - K.g.n < (fBlok Kf).n := by omega
      have hueq : u = K.g.n + (u - K.g.n) := by omega
      rw [hueq, ikiBlokYapistir_derece_sag hj hx hy (by omega)]
      have hj0 : u - K.g.n ≠ 0 := by omega
      have hj1 : u - K.g.n ≠ 1 := by omega
      simp [hj0, hj1, hfo (u - K.g.n) hj hj0 hj1]

theorem dereceYardimci : DereceYardimci :=
  { bosIkiBlok_basit := bosIkiBlok_basit_p
    qBlok_basit := kenarListesinden_basit 4 _
    rBlok_basit := kenarListesinden_basit 2 _
    ikiBlokYapistir_basit := ikiBlokYapistir_basit_p
    fBlok_basit := fun hf => (fBlok_ozellik hf).1
    ekleAtom_gecerli := fun {K A} hK hA => by
      cases A with
      | sQ => exact ekleQ_gecerli hK
      | sR => exact ekleR_gecerli hK
      | sF Kf S => exact ekleF_gecerli hK hA }
end DY

namespace Ortak
/-! ### 1. Core List Helpers (Mathlib-free) -/

private theorem head?_app_left {xs ys : List Nat} (hxs : xs ≠ []) :
    (xs ++ ys).head? = xs.head? := by
  cases xs with
  | nil => contradiction
  | cons a t => rfl

private theorem getLast?_app_right {xs ys : List Nat} (hys : ys ≠ []) :
    (xs ++ ys).getLast? = ys.getLast? := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil =>
      cases ys with
      | nil => contradiction
      | cons b s =>
        simp [List.getLast?_cons_cons]
    | cons c r =>
      simpa [List.cons_append, List.getLast?_cons_cons] using ih

private theorem getLast_cons_ne {a : Nat} {t : List Nat} (ht : t ≠ []) :
    (a :: t).getLast (by simp) = t.getLast ht := by
  cases t with
  | nil => contradiction
  | cons b s => rfl

private theorem getLast_app_right {xs ys : List Nat} (hys : ys ≠ []) :
    (xs ++ ys).getLast (by intro h; exact hys (List.append_eq_nil_iff.mp h).2) = ys.getLast hys := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil =>
      exact getLast_cons_ne hys
    | cons c r =>
      have ht : c :: r ++ ys ≠ [] := by simp
      exact (getLast_cons_ne ht).trans ih

private theorem exists_append_singleton {vs : List Nat} (hne : vs ≠ []) :
    ∃ (init : List Nat) (y : Nat), vs = init ++ [y] ∧ vs.getLast hne = y := by
  induction vs with
  | nil => contradiction
  | cons a t ih =>
    cases t with
    | nil => exact ⟨[], a, rfl, rfl⟩
    | cons b s =>
      rcases ih (by simp) with ⟨init, y, heq, hgl⟩
      refine ⟨a :: init, y, by simp [heq], ?_⟩
      rw [getLast_cons_ne (by simp)]
      exact hgl

private theorem getLast?_eq_some_append {y : Nat} {vs : List Nat} (h : vs.getLast? = some y) :
    ∃ init : List Nat, vs = init ++ [y] := by
  have hne : vs ≠ [] := by intro he; simp [he] at h
  rcases exists_append_singleton hne with ⟨init, z, heq, hgl⟩
  have hzy : z = y := by
    rw [List.getLast?_eq_some_getLast hne, hgl] at h
    exact Option.some.inj h
  exact ⟨init, hzy ▸ heq⟩

private theorem getLast_eq_of_getLast? {y : Nat} {vs : List Nat}
    (hne : vs ≠ []) (h : vs.getLast? = some y) : vs.getLast hne = y := by
  rw [List.getLast?_eq_some_getLast hne] at h
  exact Option.some.inj h

private theorem head_eq_of_head? {x : Nat} {vs : List Nat}
    (hne : vs ≠ []) (h : vs.head? = some x) : vs.head hne = x := by
  rw [List.head?_eq_some_head hne] at h
  exact Option.some.inj h

private theorem head?_eq_some_cons {x : Nat} {vs : List Nat} (h : vs.head? = some x) :
    ∃ t : List Nat, vs = x :: t := by
  cases vs with
  | nil => simp at h
  | cons a t => simp at h; subst h; exact ⟨t, rfl⟩

private theorem nodup_rev {xs : List Nat} (h : xs.Nodup) : xs.reverse.Nodup := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at h
    rw [List.reverse_cons]
    exact List.nodup_append.mpr ⟨ih h.2, by simp, fun u hu v hv heq => by
      simp at hv; subst hv; subst heq
      exact h.1 (List.mem_reverse.mp hu)⟩

private theorem nodup_append_disj {xs ys : List Nat} (h : (xs ++ ys).Nodup) :
    ∀ u : Nat, u ∈ xs → u ∉ ys := by
  induction xs with
  | nil => intro _ hu; cases hu
  | cons a t ih =>
    simp only [List.cons_append, List.nodup_cons] at h
    intro u hu hy
    rcases List.mem_cons.mp hu with rfl | ht
    · exact h.1 (List.mem_append_right t hy)
    · exact ih h.2 u ht hy

private theorem nodup_of_append_left {xs ys : List Nat} (h : (xs ++ ys).Nodup) : xs.Nodup :=
  (List.nodup_append.mp h).1

private theorem nodup_of_append_right {xs ys : List Nat} (h : (xs ++ ys).Nodup) : ys.Nodup :=
  (List.nodup_append.mp h).2.1

private theorem nodup_map_on {f : Nat → Nat} :
    ∀ {xs : List Nat}, xs.Nodup →
      (∀ u v : Nat, u ∈ xs → v ∈ xs → f u = f v → u = v) →
      (xs.map f).Nodup
  | [], _, _ => by simp
  | a :: t, hnd, hinj => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_on hnd.2 (fun u v hu hv =>
      hinj u v (List.mem_cons_of_mem a hu) (List.mem_cons_of_mem a hv))⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨b, hb, hfb⟩
    have hab : a = b := hinj a b (by simp) (List.mem_cons_of_mem a hb) hfb.symm
    exact hnd.1 (hab ▸ hb)

private theorem list_split_first (P : Nat → Bool) :
    ∀ (xs : List Nat), (∃ u : Nat, u ∈ xs ∧ P u = true) →
      ∃ (pre : List Nat) (v : Nat) (post : List Nat),
        xs = pre ++ v :: post ∧ (∀ u : Nat, u ∈ pre → P u = false) ∧ P v = true
  | [], ⟨_, hu, _⟩ => by cases hu
  | a :: rest, hex => by
    cases hPa : P a with
    | true =>
      exact ⟨[], a, rest, rfl, And.intro (fun _ hu => by cases hu) hPa⟩
    | false =>
      have hex' : ∃ u : Nat, u ∈ rest ∧ P u = true := by
        rcases hex with ⟨u, hu, hPu⟩
        rcases List.mem_cons.mp hu with rfl | hr
        · rw [hPa] at hPu; cases hPu
        · exact ⟨u, hr, hPu⟩
      rcases list_split_first P rest hex' with ⟨pre, v, post, heq, hpre, hv⟩
      refine ⟨a :: pre, v, post, by simp [heq], ?_, hv⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hpr
      · exact hPa
      · exact hpre u hpr

private theorem not_forall_lt_of_lt_not {n1 : Nat} {xs : List Nat}
    (h : ¬ ∀ u : Nat, u ∈ xs → u < n1) : ∃ u : Nat, u ∈ xs ∧ n1 ≤ u := by
  apply Classical.byContradiction
  intro hno
  exact h (fun u hu => Classical.byContradiction fun hnl => hno ⟨u, hu, by omega⟩)

private theorem not_forall_ge_of_ge_not {n1 : Nat} {xs : List Nat}
    (h : ¬ ∀ u : Nat, u ∈ xs → n1 ≤ u) : ∃ u : Nat, u ∈ xs ∧ u < n1 := by
  apply Classical.byContradiction
  intro hno
  exact h (fun u hu => Classical.byContradiction fun hng => hno ⟨u, hu, by omega⟩)

/-! ### 2. Walk / Path Helpers -/

private theorem zincirKomsu_cons_inv {G : Cizge} {a : Nat} {rest : List Nat}
    (h : ZincirKomsu G (a :: rest)) : ZincirKomsu G rest := by
  cases rest with
  | nil => trivial
  | cons _ _ => exact h.2

private theorem zincirKomsu_append_left {G : Cizge} {xs ys : List Nat}
    (h : ZincirKomsu G (xs ++ ys)) : ZincirKomsu G xs := by
  induction xs with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => trivial
    | cons b t =>
      simp [List.cons_append, ZincirKomsu] at h
      exact ⟨h.1, ih h.2⟩

private theorem zincirKomsu_append_right {G : Cizge} {xs ys : List Nat}
    (h : ZincirKomsu G (xs ++ ys)) : ZincirKomsu G ys := by
  induction xs with
  | nil => exact h
  | cons _ rest ih =>
    exact ih (zincirKomsu_cons_inv (by simpa [List.cons_append] using h))

private theorem zincirKomsu_append_edge {G : Cizge} {xs ys : List Nat}
    (hxs : xs ≠ []) (hys : ys ≠ [])
    (h : ZincirKomsu G (xs ++ ys)) :
    G.adj (xs.getLast hxs) (ys.head hys) = true := by
  induction xs with
  | nil => contradiction
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases ys with
      | nil => contradiction
      | cons b t =>
        simp [List.cons_append, ZincirKomsu] at h
        simpa using h.1
    | cons b t =>
      simp [List.cons_append, ZincirKomsu] at h
      exact ih (by simp) h.2

private theorem zincirKomsu_append {G : Cizge} {xs ys : List Nat}
    (hxs : xs ≠ []) (hys : ys ≠ [])
    (hx : ZincirKomsu G xs) (hy : ZincirKomsu G ys)
    (he : G.adj (xs.getLast hxs) (ys.head hys) = true) :
    ZincirKomsu G (xs ++ ys) := by
  induction xs with
  | nil => contradiction
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases ys with
      | nil => contradiction
      | cons b t =>
        simpa [ZincirKomsu] using And.intro he hy
    | cons b t =>
      have hbt : (b :: t) ≠ [] := by simp
      have he' : G.adj ((b :: t).getLast hbt) (ys.head hys) = true := by
        rw [← getLast_cons_ne hbt]
        exact he
      exact ⟨hx.1, ih hbt hx.2 he'⟩

private theorem zincirKomsu_reverse {G : Cizge} (hB : Basit G) :
    ∀ {xs : List Nat}, ZincirKomsu G xs → ZincirKomsu G xs.reverse
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, h => by
    have hrev : ZincirKomsu G (b :: rest).reverse := zincirKomsu_reverse hB h.2
    have hlast : (b :: rest).reverse.getLast (by simp) = b := by simp
    have hba : G.adj b a = true := by rw [hB.2.1 b a]; exact h.1
    rw [List.reverse_cons]
    exact zincirKomsu_append (by simp) (by simp) hrev trivial (by rw [hlast]; simpa using hba)

private theorem zincirKomsu_map {G H : Cizge} {f : Nat → Nat} :
    ∀ {xs : List Nat},
      (∀ u v : Nat, u ∈ xs → v ∈ xs → G.adj u v = true → H.adj (f u) (f v) = true) →
      ZincirKomsu G xs → ZincirKomsu H (xs.map f)
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | a :: b :: rest, hf, h =>
    ⟨hf a b (by simp) (by simp) h.1,
     zincirKomsu_map
       (fun u v hu hv => hf u v (List.mem_cons_of_mem a hu) (List.mem_cons_of_mem a hv))
       h.2⟩

private theorem basitYol_singleton {G : Cizge} {x : Nat} (hx : x < G.n) :
    BasitYol G x x [x] :=
  ⟨by simp, by simp, by simp, by simp,
   fun u hu => by simp at hu; subst hu; exact hx, trivial⟩

private theorem basitYol_edge {G : Cizge} (hB : Basit G) {x y : Nat}
    (he : G.adj x y = true) (hne : x ≠ y) :
    BasitYol G x y [x, y] := by
  have hxy := hB.2.2 x y he
  refine ⟨by simp, by simp, by simp, ?_, ?_, ⟨he, trivial⟩⟩
  · simp [List.nodup_cons, hne]
  · intro u hu; simp at hu; rcases hu with rfl | rfl; exact hxy.1; exact hxy.2

private theorem basitYol_ters_p {G : Cizge} (hB : Basit G) {x y : Nat} {vs : List Nat}
    (h : BasitYol G x y vs) : BasitYol G y x vs.reverse := by
  rcases h with ⟨hne, hhead, hlast, hnd, hbd, hzk⟩
  refine ⟨by simpa using hne, ?_, ?_, nodup_rev hnd, ?_, zincirKomsu_reverse hB hzk⟩
  · rw [List.head?_reverse]; exact hlast
  · rw [List.getLast?_reverse]; exact hhead
  · intro u hu; exact hbd u (List.mem_reverse.mp hu)

private theorem basitYol_map {G : Cizge} (H : Cizge) (f : Nat → Nat)
    {x y : Nat} {vs : List Nat}
    (h : BasitYol G x y vs)
    (hinj : ∀ u v : Nat, u ∈ vs → v ∈ vs → f u = f v → u = v)
    (hbdH : ∀ u : Nat, u ∈ vs → f u < H.n)
    (hedge : ∀ u v : Nat, u ∈ vs → v ∈ vs → G.adj u v = true → H.adj (f u) (f v) = true) :
    BasitYol H (f x) (f y) (vs.map f) := by
  rcases h with ⟨hne, hhead, hlast, hnd, _, hzk⟩
  refine ⟨by simpa using hne, ?_, ?_, nodup_map_on hnd hinj, ?_, zincirKomsu_map hedge hzk⟩
  · rw [List.head?_map, hhead]; rfl
  · rw [List.getLast?_map, hlast]; rfl
  · intro u hu
    rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
    exact hbdH v hv

private theorem basitYol_sub {G : Cizge} (H : Cizge) {x y : Nat} {vs : List Nat}
    (h : BasitYol G x y vs)
    (hbdH : ∀ u : Nat, u ∈ vs → u < H.n)
    (hedge : ∀ u v : Nat, u ∈ vs → v ∈ vs → G.adj u v = true → H.adj u v = true) :
    BasitYol H x y vs := by
  have := basitYol_map H id h (fun _ _ _ _ he => he) hbdH hedge
  simpa using this

private def Yuruyus (G : Cizge) (x y : Nat) (vs : List Nat) : Prop :=
  vs ≠ [] ∧ vs.head? = some x ∧ vs.getLast? = some y ∧
  (∀ u : Nat, u ∈ vs → u < G.n) ∧ ZincirKomsu G vs

private theorem yuruyus_kisalt_aux (G : Cizge) (n : Nat) :
    ∀ (x y : Nat) (vs : List Nat), vs.length ≤ n → Yuruyus G x y vs →
      ∃ p : List Nat, BasitYol G x y p ∧ ∀ u : Nat, u ∈ p → u ∈ vs := by
  induction n with
  | zero =>
    intro x y vs hlen hy
    have : vs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    exact absurd this hy.1
  | succ k ih =>
    intro x y vs hlen hy
    rcases hy with ⟨hne, hhead, hlast, hbd, hzk⟩
    cases vs with
    | nil => exact absurd rfl hne
    | cons a rest =>
      have hax : a = x := Option.some.inj hhead
      subst hax
      cases rest with
      | nil =>
        have hay : a = y := Option.some.inj hlast
        subst hay
        exact ⟨[a], basitYol_singleton (hbd a (by simp)), fun _ hu => hu⟩
      | cons b t =>
        by_cases ha : a ∈ b :: t
        · rcases List.append_of_mem ha with ⟨mid, tail, heq⟩
          have hcons : a :: b :: t = (a :: mid) ++ (a :: tail) := by
            simp [heq, List.cons_append]
          have hzk_tail : ZincirKomsu G (a :: tail) :=
            zincirKomsu_append_right (hcons ▸ hzk)
          have hlast_tail : (a :: tail).getLast? = some y := by
            have h1 := hlast
            rw [hcons, getLast?_app_right (by simp)] at h1
            exact h1
          have hbd_tail : ∀ u : Nat, u ∈ a :: tail → u < G.n :=
            fun u hu => hbd u (hcons ▸ List.mem_append_right (a :: mid) hu)
          have hlen_tail : (a :: tail).length ≤ k := by
            have h1 : (a :: b :: t).length = (a :: mid).length + (a :: tail).length := by
              rw [hcons, List.length_append]
            have h2 : 1 ≤ (a :: mid).length := by simp
            omega
          rcases ih a y (a :: tail) hlen_tail ⟨by simp, by simp, hlast_tail, hbd_tail, hzk_tail⟩
            with ⟨p, hp, hsub⟩
          refine ⟨p, hp, fun u hu => ?_⟩
          exact hcons ▸ List.mem_append_right (a :: mid) (hsub u hu)
        · have hbd_r : ∀ u : Nat, u ∈ b :: t → u < G.n :=
            fun u hu => hbd u (List.mem_cons_of_mem a hu)
          have hlast_r : (b :: t).getLast? = some y := by
            simpa [List.getLast?_cons_cons] using hlast
          have hlen_r : (b :: t).length ≤ k := by simp at hlen; omega
          rcases ih b y (b :: t) hlen_r ⟨by simp, by simp, hlast_r, hbd_r, hzk.2⟩
            with ⟨p, hp, hsub⟩
          rcases hp with ⟨_, hphead, hplast, hpnd, hpbd, hpzk⟩
          rcases head?_eq_some_cons hphead with ⟨pt, rfl⟩
          have ha_not_p : a ∉ b :: pt := fun hm => ha (hsub a hm)
          refine ⟨a :: b :: pt, ?_, ?_⟩
          · refine ⟨by simp, by simp, ?_, List.nodup_cons.mpr ⟨ha_not_p, hpnd⟩, ?_, ⟨hzk.1, hpzk⟩⟩
            · simpa [List.getLast?_cons_cons] using hplast
            · intro u hu
              rcases List.mem_cons.mp hu with rfl | ht
              · exact hbd u (by simp)
              · exact hpbd u ht
          · intro u hu
            rcases List.mem_cons.mp hu with rfl | ht
            · simp
            · exact List.mem_cons_of_mem a (hsub u ht)

private theorem basitYol_birlestir_p (G : Cizge) (a b c z : Nat) (p1 p2 : List Nat)
    (_hB : Basit G) (hp1 : BasitYol G a b p1) (hz1 : z ∉ p1)
    (hp2 : BasitYol G b c p2) (hz2 : z ∉ p2) :
    ∃ p : List Nat, BasitYol G a c p ∧ z ∉ p := by
  rcases hp1 with ⟨h1ne, h1head, h1last, _, h1bd, h1zk⟩
  rcases hp2 with ⟨_, h2head, h2last, _, h2bd, h2zk⟩
  rcases head?_eq_some_cons h2head with ⟨t2, rfl⟩
  have hy : Yuruyus G a c (p1 ++ t2) := by
    refine ⟨by intro he; exact h1ne (List.append_eq_nil_iff.mp he).1, ?_, ?_, ?_, ?_⟩
    · rw [head?_app_left h1ne]; exact h1head
    · cases t2 with
      | nil =>
        have hbc : b = c := Option.some.inj h2last
        subst hbc; simpa using h1last
      | cons d dt =>
        rw [getLast?_app_right (by simp)]
        simpa [List.getLast?_cons_cons] using h2last
    · intro u hu
      rcases List.mem_append.mp hu with h | h
      · exact h1bd u h
      · exact h2bd u (List.mem_cons_of_mem b h)
    · cases t2 with
      | nil => simpa using h1zk
      | cons d dt =>
        have hgl : p1.getLast h1ne = b := getLast_eq_of_getLast? h1ne h1last
        exact zincirKomsu_append h1ne (by simp) h1zk h2zk.2 (by rw [hgl]; exact h2zk.1)
  rcases yuruyus_kisalt_aux G (p1 ++ t2).length a c (p1 ++ t2) (Nat.le_refl _) hy
    with ⟨p, hp, hsub⟩
  refine ⟨p, hp, fun hzp => ?_⟩
  rcases List.mem_append.mp (hsub z hzp) with h | h
  · exact hz1 h
  · exact hz2 (List.mem_cons_of_mem b h)

private theorem concat_basitYol {G : Cizge} {a b c d : Nat} {xs ys : List Nat}
    (hxs : BasitYol G a b xs) (hys : BasitYol G c d ys)
    (he : G.adj b c = true)
    (hdisj : ∀ u : Nat, u ∈ xs → u ∉ ys) :
    BasitYol G a d (xs ++ ys) := by
  rcases hxs with ⟨hxne, hxh, hxl, hxnd, hxbd, hxzk⟩
  rcases hys with ⟨hyne, hyh, hyl, hynd, hybd, hyzk⟩
  refine ⟨by intro h; exact hxne (List.append_eq_nil_iff.mp h).1, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [head?_app_left hxne]
  · rwa [getLast?_app_right hyne]
  · exact List.nodup_append.mpr ⟨hxnd, hynd, fun u hu v hv heq => hdisj u hu (heq ▸ hv)⟩
  · intro u hu
    rcases List.mem_append.mp hu with h | h
    · exact hxbd u h
    · exact hybd u h
  · have hxb := getLast_eq_of_getLast? hxne hxl
    have hyc := head_eq_of_head? hyne hyh
    exact zincirKomsu_append hxne hyne hxzk hyzk (by rw [hxb, hyc]; exact he)

/-! ### 3. Polar 2-Connectivity and Ring Closure -/

private theorem kutupIkiBaglantili_bagli {K : SomutKapak}
    (hB : Basit K.g) (hx : K.x < K.g.n) (_hy : K.y < K.g.n)
    (hK : KutupIkiBaglantili K) :
    ∀ a b : Nat, a < K.g.n → b < K.g.n → ∃ p : List Nat, BasitYol K.g a b p := by
  have toX : ∀ u : Nat, u < K.g.n → ∃ p : List Nat, BasitYol K.g u K.x p := by
    intro u hu
    by_cases hux : u = K.x
    · subst hux; exact ⟨[K.x], basitYol_singleton hx⟩
    · rcases hK.2 K.x u hu hux with ⟨t, ht, htx, p1, hp1, _⟩
      rcases ht with rfl | rfl
      · exact absurd rfl htx
      · rcases hK.1 with ⟨pxy, hpxy⟩
        have hpyx := basitYol_ters_p hB hpxy
        rcases basitYol_birlestir_p K.g u K.y K.x K.g.n p1 pxy.reverse hB hp1
          (fun hm => Nat.lt_irrefl _ (hp1.2.2.2.2.1 _ hm))
          hpyx (fun hm => Nat.lt_irrefl _ (hpyx.2.2.2.2.1 _ hm)) with ⟨p, hp, _⟩
        exact ⟨p, hp⟩
  intro a b ha hb
  rcases toX a ha with ⟨pa, hpa⟩
  rcases toX b hb with ⟨pb, hpb⟩
  have hpbr := basitYol_ters_p hB hpb
  rcases basitYol_birlestir_p K.g a K.x b K.g.n pa pb.reverse hB hpa
    (fun hm => Nat.lt_irrefl _ (hpa.2.2.2.2.1 _ hm))
    hpbr (fun hm => Nat.lt_irrefl _ (hpbr.2.2.2.2.1 _ hm)) with ⟨p, hp, _⟩
  exact ⟨p, hp⟩

private theorem kutupKapat_basit {K : SomutKapak}
    (hB : Basit K.g) (hx : K.x < K.g.n) (hy : K.y < K.g.n) :
    Basit (kutupKapat K) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u
    simp only [kutupKapat]
    by_cases hu : u < K.g.n
    · simp [hu, hB.1 u]
    · by_cases he : u = K.g.n
      · subst he; simp [Nat.ne_of_gt hx, Nat.ne_of_gt hy]
      · simp [hu, he]
  · intro u v
    simp only [kutupKapat]
    by_cases hu : u < K.g.n <;> by_cases hv : v < K.g.n
    · simp [hu, hv, hB.2.1 u v]
    · have hun : u ≠ K.g.n := Nat.ne_of_lt hu
      by_cases hve : v = K.g.n <;> simp [hu, hv, hun, hve]
    · have hvn : v ≠ K.g.n := Nat.ne_of_lt hv
      by_cases hue : u = K.g.n <;> simp [hu, hv, hvn, hue]
    · by_cases hue : u = K.g.n <;> by_cases hve : v = K.g.n <;> simp [hu, hv, hue, hve]
      all_goals omega
  · intro u v h
    simp only [kutupKapat] at h
    by_cases hu : u < K.g.n <;> by_cases hv : v < K.g.n
    · have := hB.2.2 u v (by simpa [hu, hv] using h)
      exact ⟨Nat.lt_succ_of_lt this.1, Nat.lt_succ_of_lt this.2⟩
    · have hun : u ≠ K.g.n := Nat.ne_of_lt hu
      simp only [hu, hv, and_false, ↓reduceIte, hun] at h
      split at h
      · rename_i hve
        subst hve; exact ⟨Nat.lt_succ_of_lt hu, Nat.lt_succ_self _⟩
      · cases h
    · have hvn : v ≠ K.g.n := Nat.ne_of_lt hv
      simp only [hu, hv, false_and, ↓reduceIte] at h
      split at h
      · rename_i hue
        subst hue; exact ⟨Nat.lt_succ_self _, Nat.lt_succ_of_lt hv⟩
      · simp at h
    · simp only [hu, hv, and_false, ↓reduceIte] at h
      split at h
      · rename_i hue
        simp at h
        rcases h with rfl | rfl <;> omega
      · split at h
        · simp at h
          rcases h with rfl | rfl <;> omega
        · cases h

private theorem zincirKomsu_from_kutupKapat {K : SomutKapak} :
    ∀ ls : List Nat, (∀ w : Nat, w ∈ ls → w < K.g.n) →
      ZincirKomsu (kutupKapat K) ls → ZincirKomsu K.g ls
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | a :: b :: tr, hbdl, hzl =>
    ⟨by have ha := hbdl a (by simp); have hb := hbdl b (by simp)
        simpa [kutupKapat, ha, hb] using hzl.1,
     zincirKomsu_from_kutupKapat (b :: tr) (fun w hw => hbdl w (List.mem_cons_of_mem a hw)) hzl.2⟩

private theorem kutupIkiBaglantili_iff_p (K : SomutKapak)
    (hB : Basit K.g) (hx : K.x < K.g.n) (hy : K.y < K.g.n) (_hxy : K.x ≠ K.y) :
    IkiBaglantili (kutupKapat K) ↔ KutupIkiBaglantili K := by
  constructor
  · intro hIki
    have hK_xy : ∃ vs : List Nat, BasitYol K.g K.x K.y vs := by
      rcases hIki.2 K.g.n K.x K.y (Nat.lt_succ_of_lt hx) (Nat.lt_succ_of_lt hy)
        (Nat.ne_of_lt hx) (Nat.ne_of_lt hy) with ⟨vs, hvs, hnot⟩
      rcases hvs with ⟨hne, hh, hl, hnd, hbd, hzk⟩
      have hbdK : ∀ u : Nat, u ∈ vs → u < K.g.n := by
        intro u hu
        have hlt : u < K.g.n + 1 := hbd u hu
        have hne_n : u ≠ K.g.n := fun he => hnot (he ▸ hu)
        omega
      exact ⟨vs, hne, hh, hl, hnd, hbdK, zincirKomsu_from_kutupKapat vs hbdK hzk⟩
    have hReachLt : ∀ z u : Nat, z < K.g.n → u < K.g.n → u ≠ z →
        ∃ t : Nat, (t = K.x ∨ t = K.y) ∧ t ≠ z ∧ ∃ vs : List Nat, BasitYol K.g u t vs ∧ z ∉ vs := by
      intro z u hzn hu huz
      rcases hIki.2 z u K.g.n (Nat.lt_succ_of_lt hu) (Nat.lt_succ_self _) huz (Nat.ne_of_gt hzn)
        with ⟨vs, hvs, hnot⟩
      rcases hvs with ⟨_, hh, hl, hnd, hbd, hzk⟩
      rcases getLast?_eq_some_append hl with ⟨init, rfl⟩
      have hinit_ne : init ≠ [] := by
        intro he; subst he; simp at hh; subst hh; exact absurd hu (Nat.lt_irrefl _)
      let t := init.getLast hinit_ne
      have ht_mem : t ∈ init := List.getLast_mem hinit_ne
      have hn_not_init : K.g.n ∉ init := fun hm =>
        nodup_append_disj hnd K.g.n hm (by simp)
      have hinit_lt : ∀ w : Nat, w ∈ init → w < K.g.n := by
        intro w hw
        have hlt : w < K.g.n + 1 := hbd w (List.mem_append_left [K.g.n] hw)
        have hne_w : w ≠ K.g.n := fun he => hn_not_init (he ▸ hw)
        omega
      have he_tn : (kutupKapat K).adj t K.g.n = true :=
        zincirKomsu_append_edge hinit_ne (by simp) hzk
      have ht_lt : t < K.g.n := hinit_lt t ht_mem
      have ht_pole : t = K.x ∨ t = K.y := by
        simpa [kutupKapat, ht_lt, Nat.ne_of_lt ht_lt] using he_tn
      have ht_ne_z : t ≠ z := fun he => hnot (List.mem_append_left [K.g.n] (he ▸ ht_mem))
      have hz_not_init : z ∉ init := fun hm => hnot (List.mem_append_left [K.g.n] hm)
      refine ⟨t, ht_pole, ht_ne_z, init, ⟨hinit_ne, ?_,
        List.getLast?_eq_some_getLast hinit_ne, nodup_of_append_left hnd, hinit_lt,
        zincirKomsu_from_kutupKapat init hinit_lt (zincirKomsu_append_left hzk)⟩, hz_not_init⟩
      rwa [head?_app_left hinit_ne] at hh
    refine ⟨hK_xy, ?_⟩
    intro z u hu huz
    by_cases hzn : z < K.g.n
    · exact hReachLt z u hzn hu huz
    · have htoX : ∃ p : List Nat, BasitYol K.g u K.x p := by
        by_cases hux : u = K.x
        · subst hux; exact ⟨[K.x], basitYol_singleton hx⟩
        · rcases hReachLt K.x u hx hu hux with ⟨t, ht, htx, p1, hp1, _⟩
          rcases ht with rfl | rfl
          · exact absurd rfl htx
          · rcases hK_xy with ⟨pxy, hpxy⟩
            have hpyx := basitYol_ters_p hB hpxy
            rcases basitYol_birlestir_p K.g u K.y K.x K.g.n p1 pxy.reverse hB hp1
              (fun hm => Nat.lt_irrefl _ (hp1.2.2.2.2.1 _ hm))
              hpyx (fun hm => Nat.lt_irrefl _ (hpyx.2.2.2.2.1 _ hm)) with ⟨p, hp, _⟩
            exact ⟨p, hp⟩
      rcases htoX with ⟨p, hp⟩
      exact ⟨K.x, Or.inl rfl, by omega, p, hp, fun hm => by have := hp.2.2.2.2.1 z hm; omega⟩
  · intro hK
    have hBK := kutupKapat_basit hB hx hy
    refine ⟨by change 3 ≤ K.g.n + 1; omega, ?_⟩
    intro z a b ha hb haz hbz
    change a < K.g.n + 1 at ha
    change b < K.g.n + 1 at hb
    by_cases hzn : z = K.g.n
    · subst hzn
      rcases kutupIkiBaglantili_bagli hB hx hy hK a b (by omega) (by omega) with ⟨p, hp⟩
      have hpK := basitYol_sub (kutupKapat K) hp
        (fun u hu => Nat.lt_succ_of_lt (hp.2.2.2.2.1 u hu))
        (fun u v hu hv he => by
          have hu' := hp.2.2.2.2.1 u hu; have hv' := hp.2.2.2.2.1 v hv
          simp [kutupKapat, hu', hv', he])
      exact ⟨p, hpK, fun hm => Nat.lt_irrefl _ (hp.2.2.2.2.1 _ hm)⟩
    · have toTop : ∀ w : Nat, w < K.g.n + 1 → w ≠ z →
          ∃ p : List Nat, BasitYol (kutupKapat K) w K.g.n p ∧ z ∉ p := by
        intro w hw hwz
        by_cases hwn : w = K.g.n
        · subst hwn
          exact ⟨[K.g.n], basitYol_singleton (Nat.lt_succ_self _), by simp [hwz.symm]⟩
        · rcases hK.2 z w (by omega) hwz with ⟨t, ht, htz, p1, hp1, hz1⟩
          have hp1K := basitYol_sub (kutupKapat K) hp1
            (fun u hu => Nat.lt_succ_of_lt (hp1.2.2.2.2.1 u hu))
            (fun u v hu hv he => by
              have hu' := hp1.2.2.2.2.1 u hu; have hv' := hp1.2.2.2.2.1 v hv
              simp [kutupKapat, hu', hv', he])
          have ht_lt : t < K.g.n := by rcases ht with rfl | rfl <;> assumption
          have het : (kutupKapat K).adj t K.g.n = true := by
            simp [kutupKapat, ht_lt, Nat.ne_of_lt ht_lt, ht]
          have hp2 := basitYol_edge hBK het (Nat.ne_of_lt ht_lt)
          have hz2 : z ∉ [t, K.g.n] := by simp [htz.symm, hzn]
          exact basitYol_birlestir_p (kutupKapat K) w t K.g.n z p1 [t, K.g.n] hBK hp1K hz1 hp2 hz2
      rcases toTop a ha haz with ⟨pa, hpa, hza⟩
      rcases toTop b hb hbz with ⟨pb, hpb, hzb⟩
      exact basitYol_birlestir_p (kutupKapat K) a K.g.n b z pa pb.reverse hBK hpa hza
        (basitYol_ters_p hBK hpb) (by simpa using hzb)

/-! ### 4. Seam Helpers for `ikiBlokYapistir` -/

private theorem iki_adj_RL {G1 G2 : Cizge} {x1 y1 x2 y2 u v : Nat}
    (hu1 : G1.n ≤ u) (hu2 : u < G1.n + G2.n) (hv : v < G1.n)
    (he : (ikiBlokYapistir G1 G2 x1 y1 x2 y2).adj u v = true) :
    (v = x1 ∧ u = G1.n + x2) ∨ (v = y1 ∧ u = G1.n + y2) := by
  have hnu : ¬(u < G1.n) := by omega
  simp [ikiBlokYapistir, hnu, hu2, hv] at he
  rcases he with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact Or.inl ⟨rfl, by omega⟩
  · exact Or.inr ⟨rfl, by omega⟩

private theorem iki_adj_LR {G1 G2 : Cizge} {x1 y1 x2 y2 u v : Nat}
    (hu : u < G1.n) (hv1 : G1.n ≤ v) (hv2 : v < G1.n + G2.n)
    (he : (ikiBlokYapistir G1 G2 x1 y1 x2 y2).adj u v = true) :
    (u = x1 ∧ v = G1.n + x2) ∨ (u = y1 ∧ v = G1.n + y2) := by
  have hnv : ¬(v < G1.n) := by omega
  simp [ikiBlokYapistir, hu, hnv, hv2] at he
  rcases he with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact Or.inl ⟨rfl, by omega⟩
  · exact Or.inr ⟨rfl, by omega⟩

private theorem zincirKomsu_to_L {G1 G2 : Cizge} {x1 y1 x2 y2 : Nat} :
    ∀ {xs : List Nat},
      (∀ u : Nat, u ∈ xs → u < G1.n) →
      ZincirKomsu (ikiBlokYapistir G1 G2 x1 y1 x2 y2) xs →
      ZincirKomsu G1 xs
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | a :: b :: rest, hbd, hzk =>
    ⟨by have ha := hbd a (by simp); have hb := hbd b (by simp)
        simpa [ikiBlokYapistir, ha, hb] using hzk.1,
     zincirKomsu_to_L (fun u hu => hbd u (List.mem_cons_of_mem a hu)) hzk.2⟩

private theorem zincirKomsu_to_R {G1 G2 : Cizge} {x1 y1 x2 y2 : Nat} :
    ∀ {xs : List Nat},
      (∀ u : Nat, u ∈ xs → G1.n ≤ u ∧ u < G1.n + G2.n) →
      ZincirKomsu (ikiBlokYapistir G1 G2 x1 y1 x2 y2) xs →
      ZincirKomsu G2 (xs.map (· - G1.n))
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | a :: b :: rest, hbd, hzk => by
    have ha := hbd a (by simp)
    have hb := hbd b (by simp)
    have hna : ¬(a < G1.n) := by omega
    have hnb : ¬(b < G1.n) := by omega
    exact ⟨by simpa [ikiBlokYapistir, hna, hnb, ha.2, hb.2] using hzk.1,
      zincirKomsu_to_R (fun u hu => hbd u (List.mem_cons_of_mem a hu)) hzk.2⟩

private theorem shift_R_basitYol {G1 G2 : Cizge} {x1 y1 x2 y2 s t : Nat} {xs : List Nat}
    (hxs : BasitYol (ikiBlokYapistir G1 G2 x1 y1 x2 y2) (G1.n + s) (G1.n + t) xs)
    (hR : ∀ u : Nat, u ∈ xs → G1.n ≤ u) :
    BasitYol G2 s t (xs.map (· - G1.n)) := by
  rcases hxs with ⟨hne, hh, hl, hnd, hbd, hzk⟩
  have hbd' : ∀ u : Nat, u ∈ xs → G1.n ≤ u ∧ u < G1.n + G2.n :=
    fun u hu => ⟨hR u hu, hbd u hu⟩
  refine ⟨by simpa using hne, ?_, ?_, ?_, ?_, zincirKomsu_to_R hbd' hzk⟩
  · rw [List.head?_map, hh]; simp
  · rw [List.getLast?_map, hl]; simp
  · exact nodup_map_on hnd (fun u v hu hv heq => by have := hR u hu; have := hR v hv; omega)
  · intro u hu
    rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
    have hv' := hbd' v hv
    omega

private theorem lift_R_basitYol {G1 G2 : Cizge} {x1 y1 x2 y2 s t : Nat} {xs : List Nat}
    (hxs : BasitYol G2 s t xs) :
    BasitYol (ikiBlokYapistir G1 G2 x1 y1 x2 y2) (G1.n + s) (G1.n + t) (xs.map (G1.n + ·)) :=
  basitYol_map (ikiBlokYapistir G1 G2 x1 y1 x2 y2) (G1.n + ·) hxs
    (fun _ _ _ _ h => Nat.add_left_cancel h)
    (fun u hu => by
      change G1.n + u < G1.n + G2.n
      have := hxs.2.2.2.2.1 u hu; omega)
    (fun u v hu hv he => by
      have hu' := hxs.2.2.2.2.1 u hu
      have hv' := hxs.2.2.2.2.1 v hv
      have hnu : ¬(G1.n + u < G1.n) := by omega
      have hnv : ¬(G1.n + v < G1.n) := by omega
      have hbu : G1.n + u < G1.n + G2.n := by omega
      have hbv : G1.n + v < G1.n + G2.n := by omega
      simp [ikiBlokYapistir, hnu, hnv, hbu, hbv, he])

private theorem lift_L_basitYol {G1 G2 : Cizge} {x1 y1 x2 y2 s t : Nat} {xs : List Nat}
    (hxs : BasitYol G1 s t xs) :
    BasitYol (ikiBlokYapistir G1 G2 x1 y1 x2 y2) s t xs :=
  basitYol_sub (ikiBlokYapistir G1 G2 x1 y1 x2 y2) hxs
    (fun u hu => by
      change u < G1.n + G2.n
      have := hxs.2.2.2.2.1 u hu; omega)
    (fun u v hu hv he => by
      have hu' := hxs.2.2.2.2.1 u hu
      have hv' := hxs.2.2.2.2.1 v hv
      simp [ikiBlokYapistir, hu', hv', he])

private theorem halkaKapat_ikiBaglantili_p (hDY : DereceYardimci)
    (K1 K2 : SomutKapak) (hK : KesimKosul K1.g K2.g K1.x K1.y K2.x K2.y)
    (h1 : KutupIkiBaglantili K1) (h2 : KutupIkiBaglantili K2) :
    IkiBaglantili (halkaKapat K1 K2) := by
  rcases hK with ⟨hB1, hB2, hx1, hy1, _hxy1, hx2, hy2, _hxy2⟩
  have hBG : Basit (halkaKapat K1 K2) := hDY.ikiBlokYapistir_basit hB1 hB2
  refine ⟨by change 3 ≤ K1.g.n + K2.g.n; omega, ?_⟩
  intro z a b ha hb haz hbz
  have hseamX : (halkaKapat K1 K2).adj K1.x (K1.g.n + K2.x) = true := by
    have hnl : ¬(K1.g.n + K2.x < K1.g.n) := by omega
    have hbl : K1.g.n + K2.x < K1.g.n + K2.g.n := by omega
    simp [halkaKapat, ikiBlokYapistir, hx1, hnl, hbl]
  have hseamY : (halkaKapat K1 K2).adj K1.y (K1.g.n + K2.y) = true := by
    have hnl : ¬(K1.g.n + K2.y < K1.g.n) := by omega
    have hbl : K1.g.n + K2.y < K1.g.n + K2.g.n := by omega
    simp [halkaKapat, ikiBlokYapistir, hy1, hnl, hbl]
  by_cases hzL : z < K1.g.n
  · have toHub : ∀ w : Nat, w < (halkaKapat K1 K2).n → w ≠ z →
        ∃ p : List Nat, BasitYol (halkaKapat K1 K2) w (K1.g.n + K2.x) p ∧ z ∉ p := by
      intro w hw hwz
      by_cases hwL : w < K1.g.n
      · rcases h1.2 z w hwL hwz with ⟨t1, ht1, ht1z, p1, hp1, hz1⟩
        have hp1G : BasitYol (halkaKapat K1 K2) w t1 p1 := lift_L_basitYol hp1
        rcases ht1 with rfl | rfl
        · have he := basitYol_edge hBG hseamX (by omega)
          exact basitYol_birlestir_p (halkaKapat K1 K2) w K1.x (K1.g.n + K2.x) z p1 [K1.x, K1.g.n + K2.x]
            hBG hp1G hz1 he (by simp [ht1z.symm]; omega)
        · have he := basitYol_edge hBG hseamY (by omega)
          rcases basitYol_birlestir_p (halkaKapat K1 K2) w K1.y (K1.g.n + K2.y) z p1 [K1.y, K1.g.n + K2.y]
            hBG hp1G hz1 he (by simp [ht1z.symm]; omega) with ⟨p12, hp12, hz12⟩
          rcases h2.1 with ⟨p2, hp2⟩
          have hp2G : BasitYol (halkaKapat K1 K2) (K1.g.n + K2.y) (K1.g.n + K2.x) (p2.reverse.map (K1.g.n + ·)) :=
            lift_R_basitYol (basitYol_ters_p hB2 hp2)
          exact basitYol_birlestir_p (halkaKapat K1 K2) w (K1.g.n + K2.y) (K1.g.n + K2.x) z
            p12 (p2.reverse.map (K1.g.n + ·)) hBG hp12 hz12 hp2G
            (by intro hm; rcases List.mem_map.mp hm with ⟨_, _, hv⟩; omega)
      · have hw2 : w - K1.g.n < K2.g.n := by change w < K1.g.n + K2.g.n at hw; omega
        rcases kutupIkiBaglantili_bagli hB2 hx2 hy2 h2 (w - K1.g.n) K2.x hw2 hx2 with ⟨p2, hp2⟩
        have hp2G : BasitYol (halkaKapat K1 K2) (K1.g.n + (w - K1.g.n)) (K1.g.n + K2.x) (p2.map (K1.g.n + ·)) :=
          lift_R_basitYol hp2
        have hweq : K1.g.n + (w - K1.g.n) = w := by omega
        rw [hweq] at hp2G
        exact ⟨p2.map (K1.g.n + ·), hp2G, by intro hm; rcases List.mem_map.mp hm with ⟨_, _, hv⟩; omega⟩
    rcases toHub a ha haz with ⟨pa, hpa, hza⟩
    rcases toHub b hb hbz with ⟨pb, hpb, hzb⟩
    exact basitYol_birlestir_p (halkaKapat K1 K2) a (K1.g.n + K2.x) b z pa pb.reverse hBG hpa hza
      (basitYol_ters_p hBG hpb) (by simpa using hzb)
  · have toHub : ∀ w : Nat, w < (halkaKapat K1 K2).n → w ≠ z →
        ∃ p : List Nat, BasitYol (halkaKapat K1 K2) w K1.x p ∧ z ∉ p := by
      intro w hw hwz
      by_cases hwL : w < K1.g.n
      · rcases kutupIkiBaglantili_bagli hB1 hx1 hy1 h1 w K1.x hwL hx1 with ⟨p1, hp1⟩
        exact ⟨p1, lift_L_basitYol hp1, fun hm => by have := hp1.2.2.2.2.1 z hm; omega⟩
      · have hw2 : w - K1.g.n < K2.g.n := by change w < K1.g.n + K2.g.n at hw; omega
        have hzw2 : w - K1.g.n ≠ z - K1.g.n := by omega
        rcases h2.2 (z - K1.g.n) (w - K1.g.n) hw2 hzw2 with ⟨t2, ht2, _ht2z, p2, hp2, hz2⟩
        have hp2G : BasitYol (halkaKapat K1 K2) (K1.g.n + (w - K1.g.n)) (K1.g.n + t2) (p2.map (K1.g.n + ·)) :=
          lift_R_basitYol hp2
        have hweq : K1.g.n + (w - K1.g.n) = w := by omega
        rw [hweq] at hp2G
        have hz2G : z ∉ p2.map (K1.g.n + ·) := by
          intro hm; rcases List.mem_map.mp hm with ⟨v, hv, hve⟩
          have : v = z - K1.g.n := by omega
          exact hz2 (this ▸ hv)
        rcases ht2 with rfl | rfl
        · have he := basitYol_ters_p hBG (basitYol_edge hBG hseamX (by omega))
          exact basitYol_birlestir_p (halkaKapat K1 K2) w (K1.g.n + K2.x) K1.x z
            (p2.map (K1.g.n + ·)) [K1.x, K1.g.n + K2.x].reverse hBG hp2G hz2G he (by simp; omega)
        · have he := basitYol_ters_p hBG (basitYol_edge hBG hseamY (by omega))
          rcases basitYol_birlestir_p (halkaKapat K1 K2) w (K1.g.n + K2.y) K1.y z
            (p2.map (K1.g.n + ·)) [K1.y, K1.g.n + K2.y].reverse hBG hp2G hz2G he (by simp; omega)
            with ⟨p21, hp21, hz21⟩
          rcases h1.1 with ⟨p1, hp1⟩
          have hp1r := basitYol_ters_p hB1 hp1
          have hp1G : BasitYol (halkaKapat K1 K2) K1.y K1.x p1.reverse := lift_L_basitYol hp1r
          exact basitYol_birlestir_p (halkaKapat K1 K2) w K1.y K1.x z p21 p1.reverse hBG hp21 hz21 hp1G
            (fun hm => by have := hp1r.2.2.2.2.1 z hm; omega)
    rcases toHub a ha haz with ⟨pa, hpa, hza⟩
    rcases toHub b hb hbz with ⟨pb, hpb, hzb⟩
    exact basitYol_birlestir_p (halkaKapat K1 K2) a K1.x b z pa pb.reverse hBG hpa hza
      (basitYol_ters_p hBG hpb) (by simpa using hzb)

/-! ### 5. Right and Left Path Decomposition -/

private theorem ikiBlokYapistir_sagYol_iff_p
    (G1 G2 : Cizge) (x1 y1 x2 y2 a2 b2 m : Nat)
    (hK : KesimKosul G1 G2 x1 y1 x2 y2)
    (_ha2 : a2 < G2.n) (_hb2 : b2 < G2.n) (_hab2 : a2 ≠ b2) :
    (∃ vs : List Nat, BasitYol (ikiBlokYapistir G1 G2 x1 y1 x2 y2) (G1.n + a2) (G1.n + b2) vs ∧ vs.length = m) ↔
      (∃ vs2 : List Nat, BasitYol G2 a2 b2 vs2 ∧ vs2.length = m) ∨
      (∃ (p1 ps pe : List Nat), BasitYol G1 x1 y1 p1 ∧
        ((BasitYol G2 a2 x2 ps ∧ BasitYol G2 y2 b2 pe) ∨
         (BasitYol G2 a2 y2 ps ∧ BasitYol G2 x2 b2 pe)) ∧
        (∀ v : Nat, v ∈ ps → v ∉ pe) ∧ m = ps.length + p1.length + pe.length) := by
  rcases hK with ⟨hB1, _hB2, hx1, hy1, _hxy1, _hx2, _hy2, _hxy2⟩
  let G := ikiBlokYapistir G1 G2 x1 y1 x2 y2
  constructor
  · rintro ⟨vs, hvs, rfl⟩
    by_cases hL : ∃ u : Nat, u ∈ vs ∧ decide (u < G1.n) = true
    · rcases list_split_first (fun u => decide (u < G1.n)) vs hL with ⟨psR, vIn, rest1, hvs1, hpsR_all, hvIn⟩
      have hvIn_lt : vIn < G1.n := of_decide_eq_true hvIn
      have hpsR_ge : ∀ u : Nat, u ∈ psR → G1.n ≤ u := fun u hu => by
        have := of_decide_eq_false (hpsR_all u hu); omega
      have hpsR_ne : psR ≠ [] := by
        intro he; subst he
        have := hvs.2.1; rw [hvs1] at this; simp at this; omega
      have hvs_bd := hvs.2.2.2.2.1
      have hvs_zk := hvs.2.2.2.2.2
      have hvs_nd := hvs.2.2.2.1
      have he_in : G.adj (psR.getLast hpsR_ne) vIn = true :=
        zincirKomsu_append_edge hpsR_ne (by simp) (hvs1 ▸ hvs_zk)
      have hlast_ge : G1.n ≤ psR.getLast hpsR_ne := hpsR_ge _ (List.getLast_mem hpsR_ne)
      have hlast_lt : psR.getLast hpsR_ne < G1.n + G2.n :=
        hvs_bd _ (hvs1 ▸ List.mem_append_left (vIn :: rest1) (List.getLast_mem hpsR_ne))
      have hin_seam := iki_adj_RL hlast_ge hlast_lt hvIn_lt he_in
      have hR_rest1 : ∃ w : Nat, w ∈ vIn :: rest1 ∧ decide (G1.n ≤ w) = true := by
        have hgl : (vIn :: rest1).getLast? = some (G1.n + b2) := by
          have h1 := hvs.2.2.1; rw [hvs1, getLast?_app_right (by simp)] at h1; exact h1
        exact ⟨G1.n + b2, List.mem_of_getLast? hgl, decide_eq_true (by omega)⟩
      rcases list_split_first (fun u => decide (G1.n ≤ u)) (vIn :: rest1) hR_rest1
        with ⟨p1L, wOut, rest2, hvr, hp1L_all, hwOut⟩
      have hwOut_ge : G1.n ≤ wOut := of_decide_eq_true hwOut
      have hp1L_lt : ∀ u : Nat, u ∈ p1L → u < G1.n := fun u hu => by
        have := of_decide_eq_false (hp1L_all u hu); omega
      have hp1L_ne : p1L ≠ [] := by
        intro he; subst he; simp at hvr; omega
      have hvs2 : vs = psR ++ (p1L ++ (wOut :: rest2)) := by rw [hvs1, hvr]
      have hvs3 : vs = (psR ++ p1L) ++ (wOut :: rest2) := by rw [hvs2, List.append_assoc]
      have he_out : G.adj (p1L.getLast hp1L_ne) wOut = true :=
        zincirKomsu_append_edge hp1L_ne (by simp) (hvr ▸ zincirKomsu_append_right (hvs1 ▸ hvs_zk))
      have hp1_last_lt : p1L.getLast hp1L_ne < G1.n := hp1L_lt _ (List.getLast_mem hp1L_ne)
      have hwOut_lt : wOut < G1.n + G2.n :=
        hvs_bd _ (hvs2 ▸ List.mem_append_right psR (List.mem_append_right p1L (by simp)))
      have hout_seam := iki_adj_LR hp1_last_lt hwOut_ge hwOut_lt he_out
      have h_ne_w : psR.getLast hpsR_ne ≠ wOut := by
        intro heq
        exact nodup_append_disj (hvs3 ▸ hvs_nd) (psR.getLast hpsR_ne)
          (List.mem_append_left p1L (List.getLast_mem hpsR_ne)) (heq ▸ by simp)
      have hp1L_head : p1L.head? = some vIn := by
        have h1 : (vIn :: rest1).head? = some vIn := rfl
        rw [hvr, head?_app_left hp1L_ne] at h1; exact h1
      have hpsR_head : psR.head? = some (G1.n + a2) := by
        have h1 := hvs.2.1; rw [hvs1, head?_app_left hpsR_ne] at h1; exact h1
      have hpeR_last : (wOut :: rest2).getLast? = some (G1.n + b2) := by
        have h1 := hvs.2.2.1; rw [hvs3, getLast?_app_right (by simp)] at h1; exact h1
      have hdisj_LR : ∀ u : Nat, u ∈ p1L → u ∉ wOut :: rest2 :=
        fun u hu => nodup_append_disj (hvs3 ▸ hvs_nd) u (List.mem_append_right psR hu)
      have hboth_poles : x1 ∈ p1L ∧ y1 ∈ p1L := by
        rcases hin_seam with ⟨rfl, hpsx⟩ | ⟨rfl, hpsy⟩ <;> rcases hout_seam with ⟨hplx, hwox⟩ | ⟨hply, hwoy⟩
        · exact absurd (hpsx.trans hwox.symm) h_ne_w
        · exact ⟨List.mem_of_head? hp1L_head, hply ▸ List.getLast_mem hp1L_ne⟩
        · exact ⟨hplx ▸ List.getLast_mem hp1L_ne, List.mem_of_head? hp1L_head⟩
        · exact absurd (hpsy.trans hwoy.symm) h_ne_w
      have hpeR_ge : ∀ u : Nat, u ∈ wOut :: rest2 → G1.n ≤ u := by
        intro u hu
        apply Classical.byContradiction
        intro hnot
        rcases list_split_first (fun w => decide (w < G1.n)) (wOut :: rest2) ⟨u, hu, decide_eq_true (by omega)⟩
          with ⟨midR, badL, tail, hpe_eq, hmid_all, hbad⟩
        have hbad_lt : badL < G1.n := of_decide_eq_true hbad
        have hmid_ne : midR ≠ [] := by intro he; subst he; simp at hpe_eq; omega
        have hmid_ge : G1.n ≤ midR.getLast hmid_ne := by
          have := of_decide_eq_false (hmid_all _ (List.getLast_mem hmid_ne)); omega
        have hmid_lt : midR.getLast hmid_ne < G1.n + G2.n :=
          hvs_bd _ (hvs3 ▸ List.mem_append_right (psR ++ p1L) (hpe_eq ▸ List.mem_append_left (badL :: tail) (List.getLast_mem hmid_ne)))
        have he_bad : G.adj (midR.getLast hmid_ne) badL = true :=
          zincirKomsu_append_edge hmid_ne (by simp) (hpe_eq ▸ zincirKomsu_append_right (hvs3 ▸ hvs_zk))
        have hbad_pole := iki_adj_RL hmid_ge hmid_lt hbad_lt he_bad
        have hbad_mem : badL ∈ wOut :: rest2 := hpe_eq ▸ List.mem_append_right midR (by simp)
        rcases hbad_pole with ⟨heq, _⟩ | ⟨heq, _⟩
        · exact hdisj_LR x1 hboth_poles.1 (heq ▸ hbad_mem)
        · exact hdisj_LR y1 hboth_poles.2 (heq ▸ hbad_mem)
      have hdisj_ps_pe : ∀ u : Nat, u ∈ psR → u ∉ wOut :: rest2 :=
        fun u hu => nodup_append_disj (hvs3 ▸ hvs_nd) u (List.mem_append_left p1L hu)
      have hlen_eq : vs.length = (psR.map (· - G1.n)).length + p1L.length + ((wOut :: rest2).map (· - G1.n)).length := by
        rw [hvs3, List.length_append, List.length_append, List.length_map, List.length_map]
      have hp1L_nd : p1L.Nodup := nodup_of_append_left (nodup_of_append_right (hvs2 ▸ hvs_nd))
      have hp1L_zk : ZincirKomsu G1 p1L :=
        zincirKomsu_to_L hp1L_lt (zincirKomsu_append_left (hvr ▸ zincirKomsu_append_right (hvs1 ▸ hvs_zk)))
      have hpsR_nd : psR.Nodup := nodup_of_append_left (hvs1 ▸ hvs_nd)
      have hpsR_zk := zincirKomsu_append_left (hvs1 ▸ hvs_zk)
      have hpsR_bd : ∀ u : Nat, u ∈ psR → u < G.n :=
        fun u hu => hvs_bd u (hvs1 ▸ List.mem_append_left (vIn :: rest1) hu)
      have hpeR_nd : (wOut :: rest2).Nodup := nodup_of_append_right (hvs3 ▸ hvs_nd)
      have hpeR_zk := zincirKomsu_append_right (hvs3 ▸ hvs_zk)
      have hpeR_bd : ∀ u : Nat, u ∈ wOut :: rest2 → u < G.n :=
        fun u hu => hvs_bd u (hvs3 ▸ List.mem_append_right (psR ++ p1L) hu)
      have hdisj_shift : ∀ v : Nat, v ∈ psR.map (· - G1.n) → v ∉ (wOut :: rest2).map (· - G1.n) := by
        intro v hv1 hv2
        rcases List.mem_map.mp hv1 with ⟨u1, hu1, rfl⟩
        rcases List.mem_map.mp hv2 with ⟨u2, hu2, heq⟩
        have := hpsR_ge u1 hu1
        have := hpeR_ge u2 hu2
        have : u1 = u2 := by omega
        exact hdisj_ps_pe u1 hu1 (this ▸ hu2)
      right
      rcases hin_seam with ⟨hvx, hpsx⟩ | ⟨hvy, hpsy⟩ <;> rcases hout_seam with ⟨hplx, hwox⟩ | ⟨hply, hwoy⟩
      · exact absurd (hpsx.trans hwox.symm) h_ne_w
      · have hps : BasitYol G2 a2 x2 (psR.map (· - G1.n)) :=
          shift_R_basitYol ⟨hpsR_ne, hpsR_head, by rw [List.getLast?_eq_some_getLast hpsR_ne, hpsx], hpsR_nd, hpsR_bd, hpsR_zk⟩ hpsR_ge
        have hpe : BasitYol G2 y2 b2 ((wOut :: rest2).map (· - G1.n)) :=
          shift_R_basitYol ⟨by simp, by simp [hwoy], hpeR_last, hpeR_nd, hpeR_bd, hpeR_zk⟩ hpeR_ge
        have hp1 : BasitYol G1 x1 y1 p1L := ⟨hp1L_ne, hvx ▸ hp1L_head, by rw [List.getLast?_eq_some_getLast hp1L_ne, hply], hp1L_nd, hp1L_lt, hp1L_zk⟩
        exact ⟨p1L, psR.map (· - G1.n), (wOut :: rest2).map (· - G1.n), hp1, Or.inl ⟨hps, hpe⟩, hdisj_shift, hlen_eq⟩
      · have hps : BasitYol G2 a2 y2 (psR.map (· - G1.n)) :=
          shift_R_basitYol ⟨hpsR_ne, hpsR_head, by rw [List.getLast?_eq_some_getLast hpsR_ne, hpsy], hpsR_nd, hpsR_bd, hpsR_zk⟩ hpsR_ge
        have hpe : BasitYol G2 x2 b2 ((wOut :: rest2).map (· - G1.n)) :=
          shift_R_basitYol ⟨by simp, by simp [hwox], hpeR_last, hpeR_nd, hpeR_bd, hpeR_zk⟩ hpeR_ge
        have hp1r : BasitYol G1 y1 x1 p1L := ⟨hp1L_ne, hvy ▸ hp1L_head, by rw [List.getLast?_eq_some_getLast hp1L_ne, hplx], hp1L_nd, hp1L_lt, hp1L_zk⟩
        refine ⟨p1L.reverse, psR.map (· - G1.n), (wOut :: rest2).map (· - G1.n),
          basitYol_ters_p hB1 hp1r, Or.inr ⟨hps, hpe⟩, hdisj_shift, ?_⟩
        simpa [List.length_reverse] using hlen_eq
      · exact absurd (hpsy.trans hwoy.symm) h_ne_w
    · left
      have hR : ∀ u : Nat, u ∈ vs → G1.n ≤ u := fun u hu =>
        Classical.byContradiction fun hlt => hL ⟨u, hu, decide_eq_true (by omega)⟩
      exact ⟨vs.map (· - G1.n), shift_R_basitYol hvs hR, by simp⟩
  · rintro (⟨vs2, hvs2, rfl⟩ | ⟨p1, ps, pe, hp1, hpair, hdisj, rfl⟩)
    · exact ⟨vs2.map (G1.n + ·), lift_R_basitYol hvs2, by simp⟩
    · have hseamX_RL : G.adj (G1.n + x2) x1 = true := by
        have hnx : ¬(G1.n + x2 < G1.n) := by omega
        have hbx : G1.n + x2 < G1.n + G2.n := by omega
        simp [G, ikiBlokYapistir, hnx, hbx, hx1]
      have hseamY_RL : G.adj (G1.n + y2) y1 = true := by
        have hny : ¬(G1.n + y2 < G1.n) := by omega
        have hby : G1.n + y2 < G1.n + G2.n := by omega
        simp [G, ikiBlokYapistir, hny, hby, hy1]
      have hseamX_LR : G.adj x1 (G1.n + x2) = true := by
        have hnx : ¬(G1.n + x2 < G1.n) := by omega
        have hbx : G1.n + x2 < G1.n + G2.n := by omega
        simp [G, ikiBlokYapistir, hx1, hnx, hbx]
      have hseamY_LR : G.adj y1 (G1.n + y2) = true := by
        have hny : ¬(G1.n + y2 < G1.n) := by omega
        have hby : G1.n + y2 < G1.n + G2.n := by omega
        simp [G, ikiBlokYapistir, hy1, hny, hby]
      rcases hpair with ⟨hps, hpe⟩ | ⟨hps, hpe⟩
      · have h1 := concat_basitYol (lift_R_basitYol (G1 := G1) (x1 := x1) (y1 := y1) (x2 := x2) (y2 := y2) hps)
          (lift_L_basitYol hp1) hseamX_RL (by
            intro u hu hm; rcases List.mem_map.mp hu with ⟨_, _, rfl⟩
            have := hp1.2.2.2.2.1 _ hm; omega)
        have h2 := concat_basitYol h1
          (lift_R_basitYol (G1 := G1) (x1 := x1) (y1 := y1) (x2 := x2) (y2 := y2) hpe) hseamY_LR (by
            intro u hu hm
            rcases List.mem_map.mp hm with ⟨v, hv, rfl⟩
            rcases List.mem_append.mp hu with hps_m | hp1_m
            · rcases List.mem_map.mp hps_m with ⟨v', hv', heq⟩
              have : v' = v := by omega
              exact hdisj v' hv' (this ▸ hv)
            · have := hp1.2.2.2.2.1 _ hp1_m; omega)
        refine ⟨_, h2, ?_⟩
        simp [List.length_append, Nat.add_assoc]
      · have h1 := concat_basitYol (lift_R_basitYol (G1 := G1) (x1 := x1) (y1 := y1) (x2 := x2) (y2 := y2) hps)
          (lift_L_basitYol (basitYol_ters_p hB1 hp1)) hseamY_RL (by
            intro u hu hm; rcases List.mem_map.mp hu with ⟨_, _, rfl⟩
            have := (basitYol_ters_p hB1 hp1).2.2.2.2.1 _ hm; omega)
        have h2 := concat_basitYol h1
          (lift_R_basitYol (G1 := G1) (x1 := x1) (y1 := y1) (x2 := x2) (y2 := y2) hpe) hseamX_LR (by
            intro u hu hm
            rcases List.mem_map.mp hm with ⟨v, hv, rfl⟩
            rcases List.mem_append.mp hu with hps_m | hp1_m
            · rcases List.mem_map.mp hps_m with ⟨v', hv', heq⟩
              have : v' = v := by omega
              exact hdisj v' hv' (this ▸ hv)
            · have := (basitYol_ters_p hB1 hp1).2.2.2.2.1 _ hp1_m; omega)
        refine ⟨_, h2, ?_⟩
        simp [List.length_append, List.length_reverse, Nat.add_assoc]

private def swapV (n1 n2 u : Nat) : Nat :=
  if u < n1 then n2 + u else u - n1

private theorem swapV_invol {n1 n2 u : Nat} (hu : u < n1 + n2) :
    swapV n2 n1 (swapV n1 n2 u) = u := by
  simp only [swapV]
  by_cases h : u < n1
  · have h2 : ¬(n2 + u < n2) := by omega
    simp [h, h2]
  · have h2 : u - n1 < n2 := by omega
    simp [h, h2]; omega

private theorem swapV_adj {G1 G2 : Cizge} {x1 y1 x2 y2 u v : Nat}
    (hu : u < G1.n + G2.n) (hv : v < G1.n + G2.n) :
    (ikiBlokYapistir G2 G1 x2 y2 x1 y1).adj (swapV G1.n G2.n u) (swapV G1.n G2.n v) =
    (ikiBlokYapistir G1 G2 x1 y1 x2 y2).adj u v := by
  simp only [ikiBlokYapistir, swapV]
  by_cases h1 : u < G1.n <;> by_cases h2 : v < G1.n
  · have hn1 : ¬(G2.n + u < G2.n) := by omega
    have hn2 : ¬(G2.n + v < G2.n) := by omega
    have hb1 : G2.n + u < G2.n + G1.n := by omega
    have hb2 : G2.n + v < G2.n + G1.n := by omega
    simp [h1, h2, hn1, hn2, hb1, hb2]
  · have hn1 : ¬(G2.n + u < G2.n) := by omega
    have hb1 : G2.n + u < G2.n + G1.n := by omega
    have hv' : v - G1.n < G2.n := by omega
    simp only [h1, h2, hv, hn1, hb1, hv', ↓reduceIte, Nat.add_sub_cancel_left]
    simp only [and_comm]
  · have hn2 : ¬(G2.n + v < G2.n) := by omega
    have hb2 : G2.n + v < G2.n + G1.n := by omega
    have hu' : u - G1.n < G2.n := by omega
    simp only [h1, h2, hu, hn2, hb2, hu', ↓reduceIte, Nat.add_sub_cancel_left]
    simp only [and_comm]
  · have hu' : u - G1.n < G2.n := by omega
    have hv' : v - G1.n < G2.n := by omega
    simp [h1, h2, hu, hv, hu', hv']

private theorem ikiBlokYapistir_solYol_iff_p
    (G1 G2 : Cizge) (x1 y1 x2 y2 a1 b1 m : Nat)
    (hK : KesimKosul G1 G2 x1 y1 x2 y2)
    (ha1 : a1 < G1.n) (hb1 : b1 < G1.n) (hab1 : a1 ≠ b1) :
    (∃ vs : List Nat, BasitYol (ikiBlokYapistir G1 G2 x1 y1 x2 y2) a1 b1 vs ∧ vs.length = m) ↔
      (∃ vs1 : List Nat, BasitYol G1 a1 b1 vs1 ∧ vs1.length = m) ∨
      (∃ (p2 ps pe : List Nat), BasitYol G2 x2 y2 p2 ∧
        ((BasitYol G1 a1 x1 ps ∧ BasitYol G1 y1 b1 pe) ∨
         (BasitYol G1 a1 y1 ps ∧ BasitYol G1 x1 b1 pe)) ∧
        (∀ v : Nat, v ∈ ps → v ∉ pe) ∧ m = ps.length + p2.length + pe.length) := by
  have hK' : KesimKosul G2 G1 x2 y2 x1 y1 :=
    ⟨hK.2.1, hK.1, hK.2.2.2.2.2.1, hK.2.2.2.2.2.2.1, hK.2.2.2.2.2.2.2, hK.2.2.1, hK.2.2.2.1, hK.2.2.2.2.1⟩
  have hiff := ikiBlokYapistir_sagYol_iff_p G2 G1 x2 y2 x1 y1 a1 b1 m hK' ha1 hb1 hab1
  have hswap : (∃ vs : List Nat, BasitYol (ikiBlokYapistir G1 G2 x1 y1 x2 y2) a1 b1 vs ∧ vs.length = m) ↔
      (∃ vs : List Nat, BasitYol (ikiBlokYapistir G2 G1 x2 y2 x1 y1) (G2.n + a1) (G2.n + b1) vs ∧ vs.length = m) := by
    constructor
    · rintro ⟨vs, hvs, rfl⟩
      have hmap := basitYol_map (ikiBlokYapistir G2 G1 x2 y2 x1 y1) (swapV G1.n G2.n) hvs
        (fun u v hu hv heq => by
          have hu' : u < G1.n + G2.n := hvs.2.2.2.2.1 u hu
          have hv' : v < G1.n + G2.n := hvs.2.2.2.2.1 v hv
          have := congrArg (swapV G2.n G1.n) heq
          rwa [swapV_invol hu', swapV_invol hv'] at this)
        (fun u hu => by
          have hu' : u < G1.n + G2.n := hvs.2.2.2.2.1 u hu
          change swapV G1.n G2.n u < G2.n + G1.n
          simp only [swapV]
          by_cases h : u < G1.n <;> simp [h] <;> omega)
        (fun u v hu hv he => by
          rw [swapV_adj (hvs.2.2.2.2.1 u hu) (hvs.2.2.2.2.1 v hv)]; exact he)
      refine ⟨vs.map (swapV G1.n G2.n), ?_, by simp⟩
      simpa [swapV, ha1, hb1] using hmap
    · rintro ⟨vs, hvs, rfl⟩
      have hmap := basitYol_map (ikiBlokYapistir G1 G2 x1 y1 x2 y2) (swapV G2.n G1.n) hvs
        (fun u v hu hv heq => by
          have hu' : u < G2.n + G1.n := hvs.2.2.2.2.1 u hu
          have hv' : v < G2.n + G1.n := hvs.2.2.2.2.1 v hv
          have := congrArg (swapV G1.n G2.n) heq
          rwa [swapV_invol hu', swapV_invol hv'] at this)
        (fun u hu => by
          have hu' : u < G2.n + G1.n := hvs.2.2.2.2.1 u hu
          change swapV G2.n G1.n u < G1.n + G2.n
          simp only [swapV]
          by_cases h : u < G2.n <;> simp [h] <;> omega)
        (fun u v hu hv he => by
          rw [swapV_adj (hvs.2.2.2.2.1 u hu) (hvs.2.2.2.2.1 v hv)]; exact he)
      refine ⟨vs.map (swapV G2.n G1.n), ?_, by simp⟩
      have hna : ¬(G2.n + a1 < G2.n) := by omega
      have hnb : ¬(G2.n + b1 < G2.n) := by omega
      simpa [swapV, hna, hnb] using hmap
  exact hswap.trans hiff

/-! ### 6. Cycle Decomposition -/

private theorem basitCevrim_rotate_one {G : Cizge} {u v w : Nat} {rest : List Nat}
    (hc : BasitCevrim G (u :: v :: w :: rest)) :
    BasitCevrim G (v :: w :: (rest ++ [u])) := by
  rcases hc with ⟨u', v', w', rest', heq, hnd, hbd, hzk, hclose⟩
  cases heq
  have hnd' : ((v :: w :: rest) ++ [u]).Nodup := by
    rw [List.nodup_cons] at hnd
    exact List.nodup_append.mpr ⟨hnd.2, by simp, fun x hx y hy hxy => by
      simp at hy; subst hy; subst hxy; exact hnd.1 hx⟩
  have hbd' : ∀ z : Nat, z ∈ (v :: w :: rest) ++ [u] → z < G.n := fun z hz => by
    rcases List.mem_append.mp hz with hm | hm
    · exact hbd z (List.mem_cons_of_mem u hm)
    · simp at hm; exact hm ▸ hbd u (by simp)
  have hzk' : ZincirKomsu G ((v :: w :: rest) ++ [u]) :=
    zincirKomsu_append (by simp) (by simp) hzk.2 trivial hclose
  cases rest with
  | nil =>
    refine ⟨v, w, u, [], rfl, hnd', hbd', hzk', ?_⟩
    simpa using hzk.1
  | cons x xs =>
    refine ⟨v, w, x, xs ++ [u], rfl, hnd', hbd', hzk', ?_⟩
    have hgl : (w :: x :: (xs ++ [u])).getLast (by simp) = u := by
      exact getLast_app_right (xs := w :: x :: xs) (ys := [u]) (by simp)
    rw [hgl]
    exact hzk.1

private theorem basitCevrim_rotate_n {G : Cizge} :
    ∀ (t : Nat) {vs : List Nat}, BasitCevrim G vs →
      ∃ r : List Nat, BasitCevrim G r ∧ r.length = vs.length ∧
        r = vs.drop (t % vs.length) ++ vs.take (t % vs.length)
  | 0, vs, hc => ⟨vs, hc, rfl, by simp⟩
  | t + 1, vs, hc => by
    rcases hc with ⟨u, v, w, rest, rfl, hnd, hbd, hzk, hclose⟩
    have hc1 : BasitCevrim G (v :: w :: (rest ++ [u])) :=
      basitCevrim_rotate_one ⟨u, v, w, rest, rfl, hnd, hbd, hzk, hclose⟩
    rcases basitCevrim_rotate_n t hc1 with ⟨r, hr, hr_len, hr_eq⟩
    refine ⟨r, hr, by simp [hr_len], ?_⟩
    rw [hr_eq]
    have hlen1 : (v :: w :: (rest ++ [u])).length = (u :: v :: w :: rest).length := by simp
    rw [hlen1]
    let n := (u :: v :: w :: rest).length
    let q := t % n
    have hn_pos : 0 < n := by simp [n]
    have hq_lt : q < n := Nat.mod_lt t hn_pos
    have hstep_mod : (t + 1) % n = (q + 1) % n := by
      rw [Nat.add_mod t 1 n, Nat.mod_eq_of_lt (show 1 < n by simp [n])]
    change ((v :: w :: rest) ++ [u]).drop q ++ ((v :: w :: rest) ++ [u]).take q =
      (u :: v :: w :: rest).drop ((t + 1) % n) ++ (u :: v :: w :: rest).take ((t + 1) % n)
    rw [hstep_mod]
    by_cases hlast : q + 1 < n
    · rw [Nat.mod_eq_of_lt hlast]
      have hq_le : q ≤ (v :: w :: rest).length := by
        have hlen_n : n = (v :: w :: rest).length + 1 := by simp [n]
        omega
      have hsub0 : q - (v :: w :: rest).length = 0 := Nat.sub_eq_zero_of_le hq_le
      have hd : ((v :: w :: rest) ++ [u]).drop q = (v :: w :: rest).drop q ++ [u] := by
        rw [List.drop_append, hsub0]; rfl
      have ht : ((v :: w :: rest) ++ [u]).take q = (v :: w :: rest).take q := by
        rw [List.take_append, hsub0]; simp
      rw [hd, ht, List.drop_succ_cons, List.take_succ_cons]
      simp [List.append_assoc]
    · have hq_eq : q + 1 = n := by omega
      rw [hq_eq, Nat.mod_self]
      have hq_r : q = (v :: w :: rest).length := by simp [n] at hq_eq; omega
      rw [hq_r]
      simp

private theorem exists_RL_rotation_idx (n1 : Nat) (xs : List Nat) (hlen : 3 ≤ xs.length)
    (hLx : ∃ z : Nat, z ∈ xs ∧ z < n1) (hRx : ∃ z : Nat, z ∈ xs ∧ n1 ≤ z) :
    ∃ m : Nat, m < xs.length ∧
      (∀ h : xs.drop m ++ xs.take m ≠ [],
        (xs.drop m ++ xs.take m).head h < n1 ∧ n1 ≤ (xs.drop m ++ xs.take m).getLast h) := by
  have find_from : ∀ (d start : Nat),
      n1 ≤ xs.getD (start % xs.length) 0 →
      xs.getD ((start + d) % xs.length) 0 < n1 →
      ∃ m : Nat, m < xs.length ∧
        (∀ h : xs.drop m ++ xs.take m ≠ [],
          (xs.drop m ++ xs.take m).head h < n1 ∧ n1 ≤ (xs.drop m ++ xs.take m).getLast h) := by
    intro d
    induction d with
    | zero =>
      intro start hge hlt
      have hlt' : xs.getD (start % xs.length) 0 < n1 := by simpa using hlt
      omega
    | succ d' ihd =>
      intro start hge hlt
      by_cases hnext : xs.getD ((start + 1) % xs.length) 0 < n1
      · let m := (start + 1) % xs.length
        have hm_lt : m < xs.length := Nat.mod_lt _ (by omega)
        refine ⟨m, hm_lt, fun hr => ⟨?_, ?_⟩⟩
        · have hd_ne : xs.drop m ≠ [] := by
            intro hde; have := List.drop_eq_nil_iff.mp hde; omega
          have hhd : (xs.drop m ++ xs.take m).head hr = (xs.drop m).head hd_ne := by
            have := head?_app_left (xs := xs.drop m) (ys := xs.take m) hd_ne
            rw [List.head?_eq_some_head hr, List.head?_eq_some_head hd_ne] at this
            exact Option.some.inj this
          have hhd_eq : (xs.drop m).head hd_ne = xs[m] := by
            have hd_eq : xs.drop m = xs[m] :: xs.drop (m + 1) := by
              exact List.drop_eq_getElem_cons hm_lt
            simp only [hd_eq, List.head_cons]
          have hgetD_eq : xs.getD m 0 = xs[m] := by simp [List.getD, hm_lt]
          rw [hhd, hhd_eq]
          have := hnext; rwa [hgetD_eq] at this
        · let prev := start % xs.length
          have hp_lt : prev < xs.length := Nat.mod_lt _ (by omega)
          have hgetD_p : xs.getD prev 0 = xs[prev] := by simp [List.getD, hp_lt]
          have hmod_step : (prev + 1) % xs.length = m := by
            change (start % xs.length + 1) % xs.length = (start + 1) % xs.length
            rw [Nat.add_mod start 1 xs.length, Nat.mod_eq_of_lt (show 1 < xs.length by omega)]
          by_cases hm0 : m = 0
          · have hp_last : prev = xs.length - 1 := by
              rw [hm0] at hmod_step
              by_cases hp1 : prev + 1 < xs.length
              · rw [Nat.mod_eq_of_lt hp1] at hmod_step; omega
              · omega
            have hgl : (xs.drop m ++ xs.take m).getLast hr = xs.getLast (by intro he; simp [he] at hlen) := by
              have hre : xs.drop m ++ xs.take m = xs := by rw [hm0]; simp
              simp [hre]
            rw [hgl, List.getLast_eq_getElem]
            have := hge; rw [hgetD_p] at this
            simpa [hp_last] using this
          · have ht_ne : xs.take m ≠ [] := by
              intro hte
              have := List.length_take_of_le (Nat.le_of_lt hm_lt) (l := xs)
              rw [hte] at this; simp at this; omega
            have hp_eq : prev = m - 1 := by
              by_cases hp1 : prev + 1 < xs.length
              · rw [Nat.mod_eq_of_lt hp1] at hmod_step; omega
              · have : prev + 1 = xs.length := by omega
                rw [this, Nat.mod_self] at hmod_step; omega
            rw [getLast_app_right ht_ne, List.getLast_eq_getElem, List.getElem_take]
            have hmin_eq : min m xs.length - 1 = prev := by
              rw [Nat.min_eq_left (Nat.le_of_lt hm_lt)]; omega
            have := hge; rw [hgetD_p] at this
            simpa [hmin_eq] using this
      · have hnext_ge : n1 ≤ xs.getD ((start + 1) % xs.length) 0 := by omega
        have hend : xs.getD ((start + 1 + d') % xs.length) 0 < n1 := by
          have : start + 1 + d' = start + (d' + 1) := by omega
          rwa [this]
        exact ihd (start + 1) hnext_ge hend
  rcases hRx with ⟨wr, hwr, hwr_ge⟩
  rcases hLx with ⟨wl, hwl, hwl_lt⟩
  rcases List.getElem_of_mem hwr with ⟨ir, hir, rfl⟩
  rcases List.getElem_of_mem hwl with ⟨il, hil, rfl⟩
  have hstart : n1 ≤ xs.getD (ir % xs.length) 0 := by
    rw [Nat.mod_eq_of_lt hir]; simpa [List.getD, hir] using hwr_ge
  have hend : xs.getD ((ir + (il + xs.length - ir)) % xs.length) 0 < n1 := by
    have heq : ir + (il + xs.length - ir) = il + xs.length := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hil]; simpa [List.getD, hil] using hwl_lt
  exact find_from (il + xs.length - ir) ir hstart hend

private theorem ikiBlokYapistir_cevrim_iff_p
    (G1 G2 : Cizge) (x1 y1 x2 y2 l : Nat)
    (hK : KesimKosul G1 G2 x1 y1 x2 y2) :
    (∃ vs : List Nat, BasitCevrim (ikiBlokYapistir G1 G2 x1 y1 x2 y2) vs ∧ vs.length = l) ↔
      (∃ vs1 : List Nat, BasitCevrim G1 vs1 ∧ vs1.length = l) ∨
      (∃ vs2 : List Nat, BasitCevrim G2 vs2 ∧ vs2.length = l) ∨
      (∃ (p1 p2 : List Nat), BasitYol G1 x1 y1 p1 ∧ BasitYol G2 x2 y2 p2 ∧ l = p1.length + p2.length) := by
  rcases hK with ⟨hB1, hB2, hx1, hy1, hxy1, hx2, hy2, hxy2⟩
  let G := ikiBlokYapistir G1 G2 x1 y1 x2 y2
  constructor
  · rintro ⟨vs, hvs, rfl⟩
    by_cases hAllL : ∀ u : Nat, u ∈ vs → u < G1.n
    · left
      rcases hvs with ⟨u, v, w, rest, rfl, hnd, _, hzk, hclose⟩
      refine ⟨u :: v :: w :: rest, ⟨u, v, w, rest, rfl, hnd, hAllL,
        zincirKomsu_to_L hAllL hzk, ?_⟩, rfl⟩
      have hu := hAllL u (by simp)
      have hgl : (w :: rest).getLast (by simp) < G1.n :=
        hAllL _ (List.mem_cons_of_mem u (List.mem_cons_of_mem v (List.getLast_mem (by simp : (w :: rest) ≠ []))))
      simpa [G, ikiBlokYapistir, hgl, hu] using hclose
    · by_cases hAllR : ∀ u : Nat, u ∈ vs → G1.n ≤ u
      · right; left
        rcases hvs with ⟨u, v, w, rest, rfl, hnd, hbd, hzk, hclose⟩
        have hbd' : ∀ z : Nat, z ∈ u :: v :: w :: rest → G1.n ≤ z ∧ z < G1.n + G2.n :=
          fun z hz => ⟨hAllR z hz, hbd z hz⟩
        refine ⟨(u :: v :: w :: rest).map (· - G1.n), ?_, by simp⟩
        refine ⟨u - G1.n, v - G1.n, w - G1.n, rest.map (· - G1.n), by simp, ?_, ?_,
          zincirKomsu_to_R hbd' hzk, ?_⟩
        · exact nodup_map_on hnd (fun a b ha hb heq => by have := hAllR a ha; have := hAllR b hb; omega)
        · intro z hz
          rcases List.mem_map.mp hz with ⟨z0, hz0, rfl⟩
          have hz0b := hbd' z0 hz0
          omega
        · have hgl_mem : (v :: w :: rest).getLast (by simp) ∈ u :: v :: w :: rest :=
            List.mem_cons_of_mem u (List.getLast_mem (by simp))
          have hgl' := hbd' _ hgl_mem
          have hu' := hbd' u (by simp)
          have hng : ¬((v :: w :: rest).getLast (by simp) < G1.n) := by omega
          have hnu : ¬(u < G1.n) := by omega
          have hlast_map : ((v - G1.n) :: (w - G1.n) :: rest.map (· - G1.n)).getLast (by simp) =
              (v :: w :: rest).getLast (by simp) - G1.n := by
            change ((v :: w :: rest).map (· - G1.n)).getLast (by simp) = _
            exact List.getLast_map (by simp)
          rw [hlast_map]
          have hclose' := hclose
          simp only [ikiBlokYapistir, hng, hnu, hgl'.2, hu'.2, ↓reduceIte] at hclose'
          exact hclose'
      · right; right
        have hExL := not_forall_ge_of_ge_not hAllR
        have hExR := not_forall_lt_of_lt_not hAllL
        have hvs_ge3 : 3 ≤ vs.length := by
          rcases hvs with ⟨_, _, _, _, rfl, _⟩; simp
        rcases exists_RL_rotation_idx G1.n vs hvs_ge3 hExL hExR with ⟨m, hm_lt, hprop⟩
        rcases basitCevrim_rotate_n m hvs with ⟨r, hr, hr_len, hr_eq⟩
        rw [Nat.mod_eq_of_lt hm_lt] at hr_eq
        have hr_ends := hr_eq ▸ hprop
        rw [← hr_len]
        rcases hr with ⟨u0, v0, w0, rest0, rfl, hnd, hbd, hzk, hclose⟩
        have hends := hr_ends (by simp)
        have hu0_lt : u0 < G1.n := hends.1
        have hlast_eq : (u0 :: v0 :: w0 :: rest0).getLast (by simp) = (v0 :: w0 :: rest0).getLast (by simp) :=
          getLast_cons_ne (by simp)
        have hlast_ge : G1.n ≤ (v0 :: w0 :: rest0).getLast (by simp) := hlast_eq ▸ hends.2
        have hlast_lt : (v0 :: w0 :: rest0).getLast (by simp) < G1.n + G2.n :=
          hbd _ (List.mem_cons_of_mem u0 (List.getLast_mem (by simp)))
        have hclose_seam := iki_adj_RL hlast_ge hlast_lt hu0_lt hclose
        have hExR0 : ∃ z : Nat, z ∈ u0 :: v0 :: w0 :: rest0 ∧ decide (G1.n ≤ z) = true :=
          ⟨_, List.mem_cons_of_mem u0 (List.getLast_mem (by simp)), decide_eq_true hlast_ge⟩
        rcases list_split_first (fun z => decide (G1.n ≤ z)) (u0 :: v0 :: w0 :: rest0) hExR0
          with ⟨segL, rHead, segR_t, hsplit, hsegL_all, hrHead⟩
        have hrHead_ge : G1.n ≤ rHead := of_decide_eq_true hrHead
        have hsegL_lt : ∀ z : Nat, z ∈ segL → z < G1.n := fun z hz => by
          have := of_decide_eq_false (hsegL_all z hz); omega
        have hsegL_ne : segL ≠ [] := by intro he; subst he; simp at hsplit; omega
        have he_out : G.adj (segL.getLast hsegL_ne) rHead = true :=
          zincirKomsu_append_edge hsegL_ne (by simp) (hsplit ▸ hzk)
        have hsegL_last_lt : segL.getLast hsegL_ne < G1.n := hsegL_lt _ (List.getLast_mem hsegL_ne)
        have hrHead_lt : rHead < G1.n + G2.n :=
          hbd _ (hsplit ▸ List.mem_append_right segL (by simp))
        have hout_seam := iki_adj_LR hsegL_last_lt hrHead_ge hrHead_lt he_out
        have hsegL_head : segL.head? = some u0 := by
          have h1 : (u0 :: v0 :: w0 :: rest0).head? = some u0 := rfl
          rw [hsplit, head?_app_left hsegL_ne] at h1; exact h1
        have hsegR_last : (rHead :: segR_t).getLast? = some ((v0 :: w0 :: rest0).getLast (by simp)) := by
          have h1 : (u0 :: v0 :: w0 :: rest0).getLast? = some ((v0 :: w0 :: rest0).getLast (by simp)) := by
            rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast (by simp)]
          rw [hsplit, getLast?_app_right (by simp)] at h1; exact h1
        have hnot_same : ¬(u0 = segL.getLast hsegL_ne ∧ (v0 :: w0 :: rest0).getLast (by simp) = rHead) := by
          rintro ⟨hu_eq, hr_eq⟩
          have hsegL_single : segL.length = 1 := by
            have hLnd := nodup_of_append_left (hsplit ▸ hnd)
            have h1 : segL.head hsegL_ne = u0 := head_eq_of_head? hsegL_ne hsegL_head
            have h2 : segL.getLast hsegL_ne = u0 := hu_eq.symm
            cases segL with
            | nil => contradiction
            | cons a t =>
              cases t with
              | nil => rfl
              | cons b t' =>
                have ha : a = u0 := h1
                have hgl_b : (b :: t').getLast (by simp) = u0 := by
                  rw [← getLast_cons_ne (by simp : (b :: t') ≠ [])]; exact h2
                rw [List.nodup_cons] at hLnd
                exact absurd (hgl_b ▸ List.getLast_mem (by simp : (b :: t') ≠ [])) (ha ▸ hLnd.1)
          have hsegR_single : (rHead :: segR_t).length = 1 := by
            have hRnd := nodup_of_append_right (hsplit ▸ hnd)
            have h2 : (rHead :: segR_t).getLast (by simp) = rHead := by
              rw [getLast_eq_of_getLast? (by simp) hsegR_last, hr_eq]
            cases segR_t with
            | nil => rfl
            | cons b t' =>
              rw [List.nodup_cons] at hRnd
              rw [getLast_cons_ne (by simp)] at h2
              exact absurd (h2 ▸ List.getLast_mem (by simp : (b :: t') ≠ [])) hRnd.1
          have htot : (u0 :: v0 :: w0 :: rest0).length = 2 := by
            rw [hsplit, List.length_append, hsegL_single, hsegR_single]
          simp at htot
        have hboth_poles : x1 ∈ segL ∧ y1 ∈ segL := by
          rcases hclose_seam with ⟨rfl, hglx⟩ | ⟨rfl, hgly⟩ <;> rcases hout_seam with ⟨hplx, hwox⟩ | ⟨hply, hwoy⟩
          · exact absurd ⟨hplx.symm, hglx.trans hwox.symm⟩ hnot_same
          · exact ⟨List.mem_of_head? hsegL_head, hply ▸ List.getLast_mem hsegL_ne⟩
          · exact ⟨hplx ▸ List.getLast_mem hsegL_ne, List.mem_of_head? hsegL_head⟩
          · exact absurd ⟨hply.symm, hgly.trans hwoy.symm⟩ hnot_same
        have hdisj_LR : ∀ z : Nat, z ∈ segL → z ∉ rHead :: segR_t :=
          nodup_append_disj (hsplit ▸ hnd)
        have hsegR_ge : ∀ z : Nat, z ∈ rHead :: segR_t → G1.n ≤ z := by
          intro z hz
          apply Classical.byContradiction
          intro hnot
          rcases list_split_first (fun w => decide (w < G1.n)) (rHead :: segR_t)
            ⟨z, hz, decide_eq_true (by omega)⟩ with ⟨midR, badL, tail, hpe_eq, hmid_all, hbad⟩
          have hbad_lt : badL < G1.n := of_decide_eq_true hbad
          have hmid_ne : midR ≠ [] := by intro he; subst he; simp at hpe_eq; omega
          have hmid_ge : G1.n ≤ midR.getLast hmid_ne := by
            have := of_decide_eq_false (hmid_all _ (List.getLast_mem hmid_ne)); omega
          have hmid_lt : midR.getLast hmid_ne < G1.n + G2.n :=
            hbd _ (hsplit ▸ List.mem_append_right segL (hpe_eq ▸ List.mem_append_left (badL :: tail) (List.getLast_mem hmid_ne)))
          have he_bad : G.adj (midR.getLast hmid_ne) badL = true :=
            zincirKomsu_append_edge hmid_ne (by simp) (hpe_eq ▸ zincirKomsu_append_right (hsplit ▸ hzk))
          have hbad_pole := iki_adj_RL hmid_ge hmid_lt hbad_lt he_bad
          have hbad_mem : badL ∈ rHead :: segR_t := hpe_eq ▸ List.mem_append_right midR (by simp)
          rcases hbad_pole with ⟨heq, _⟩ | ⟨heq, _⟩
          · exact hdisj_LR x1 hboth_poles.1 (heq ▸ hbad_mem)
          · exact hdisj_LR y1 hboth_poles.2 (heq ▸ hbad_mem)
        have hsegL_nd : segL.Nodup := nodup_of_append_left (hsplit ▸ hnd)
        have hsegL_zk : ZincirKomsu G1 segL :=
          zincirKomsu_to_L hsegL_lt (zincirKomsu_append_left (hsplit ▸ hzk))
        have hsegR_nd : (rHead :: segR_t).Nodup := nodup_of_append_right (hsplit ▸ hnd)
        have hsegR_zk := zincirKomsu_append_right (hsplit ▸ hzk)
        have hsegR_bd : ∀ z : Nat, z ∈ rHead :: segR_t → z < G.n :=
          fun z hz => hbd z (hsplit ▸ List.mem_append_right segL hz)
        have hlen_sum : (u0 :: v0 :: w0 :: rest0).length = segL.length + ((rHead :: segR_t).map (· - G1.n)).length := by
          rw [hsplit, List.length_append, List.length_map]
        rcases hclose_seam with ⟨hux, hglx⟩ | ⟨huy, hgly⟩ <;> rcases hout_seam with ⟨hplx, hwox⟩ | ⟨hply, hwoy⟩
        · exact absurd ⟨hux.trans hplx.symm, hglx.trans hwox.symm⟩ hnot_same
        · have hp1 : BasitYol G1 x1 y1 segL := ⟨hsegL_ne, hux ▸ hsegL_head, by rw [List.getLast?_eq_some_getLast hsegL_ne, hply], hsegL_nd, hsegL_lt, hsegL_zk⟩
          have hp2r : BasitYol G2 y2 x2 ((rHead :: segR_t).map (· - G1.n)) :=
            shift_R_basitYol ⟨by simp, by simp [hwoy], by rw [hsegR_last, hglx], hsegR_nd, hsegR_bd, hsegR_zk⟩ hsegR_ge
          refine ⟨segL, ((rHead :: segR_t).map (· - G1.n)).reverse, hp1, basitYol_ters_p hB2 hp2r, ?_⟩
          simpa [List.length_reverse] using hlen_sum
        · have hp1r : BasitYol G1 y1 x1 segL := ⟨hsegL_ne, huy ▸ hsegL_head, by rw [List.getLast?_eq_some_getLast hsegL_ne, hplx], hsegL_nd, hsegL_lt, hsegL_zk⟩
          have hp2 : BasitYol G2 x2 y2 ((rHead :: segR_t).map (· - G1.n)) :=
            shift_R_basitYol ⟨by simp, by simp [hwox], by rw [hsegR_last, hgly], hsegR_nd, hsegR_bd, hsegR_zk⟩ hsegR_ge
          refine ⟨segL.reverse, (rHead :: segR_t).map (· - G1.n), basitYol_ters_p hB1 hp1r, hp2, ?_⟩
          simpa [List.length_reverse] using hlen_sum
        · exact absurd ⟨huy.trans hply.symm, hgly.trans hwoy.symm⟩ hnot_same
  · rintro (⟨vs1, hvs1, rfl⟩ | ⟨vs2, hvs2, rfl⟩ | ⟨p1, p2, hp1, hp2, rfl⟩)
    · rcases hvs1 with ⟨u, v, w, rest, rfl, hnd, hbd, hzk, hclose⟩
      refine ⟨u :: v :: w :: rest, ⟨u, v, w, rest, rfl, hnd,
        fun z hz => by change z < G1.n + G2.n; have := hbd z hz; omega,
        (lift_L_basitYol (G2 := G2) (x1 := x1) (y1 := y1) (x2 := x2) (y2 := y2) (s := u)
          ⟨by simp, by simp, List.getLast?_eq_some_getLast (by simp), hnd, hbd, hzk⟩).2.2.2.2.2,
        ?_⟩, rfl⟩
      have hu := hbd u (by simp)
      have hgl : (w :: rest).getLast (by simp) < G1.n :=
        hbd _ (List.mem_cons_of_mem u (List.mem_cons_of_mem v (List.getLast_mem (by simp : (w :: rest) ≠ []))))
      have hclose' : G1.adj ((w :: rest).getLast (by simp)) u = true := by
        simpa [getLast_cons_ne (by simp : (w :: rest) ≠ [])] using hclose
      simp [ikiBlokYapistir, hgl, hu, hclose']
    · rcases hvs2 with ⟨u, v, w, rest, rfl, hnd, hbd, hzk, hclose⟩
      have hmap := lift_R_basitYol (G1 := G1) (x1 := x1) (y1 := y1) (x2 := x2) (y2 := y2) (s := u)
        ⟨by simp, by simp, List.getLast?_eq_some_getLast (by simp), hnd, hbd, hzk⟩
      refine ⟨(u :: v :: w :: rest).map (G1.n + ·), ?_, by simp⟩
      refine ⟨G1.n + u, G1.n + v, G1.n + w, rest.map (G1.n + ·), by simp, hmap.2.2.2.1, hmap.2.2.2.2.1, hmap.2.2.2.2.2, ?_⟩
      have hlast_map : ((G1.n + v) :: (G1.n + w) :: rest.map (G1.n + ·)).getLast (by simp) =
          G1.n + (v :: w :: rest).getLast (by simp) := by
        change ((v :: w :: rest).map (G1.n + ·)).getLast (by simp) = _
        exact List.getLast_map (by simp)
      rw [hlast_map]
      have hu := hbd u (by simp)
      have hgl : (w :: rest).getLast (by simp) < G2.n :=
        hbd _ (List.mem_cons_of_mem u (List.mem_cons_of_mem v (List.getLast_mem (by simp : (w :: rest) ≠ []))))
      have hng : ¬(G1.n + (w :: rest).getLast (by simp) < G1.n) := by omega
      have hnu : ¬(G1.n + u < G1.n) := by omega
      have hbg : G1.n + (w :: rest).getLast (by simp) < G1.n + G2.n := by omega
      have hbu : G1.n + u < G1.n + G2.n := by omega
      have hclose' : G2.adj ((w :: rest).getLast (by simp)) u = true := by
        simpa [getLast_cons_ne (by simp : (w :: rest) ≠ [])] using hclose
      simp [ikiBlokYapistir, hng, hnu, hbg, hbu, hclose']
    · have hp1G := lift_L_basitYol (G2 := G2) (x1 := x1) (y1 := y1) (x2 := x2) (y2 := y2) hp1
      have hp2rG := lift_R_basitYol (G1 := G1) (x1 := x1) (y1 := y1) (x2 := x2) (y2 := y2) (basitYol_ters_p hB2 hp2)
      have hseamY_LR : G.adj y1 (G1.n + y2) = true := by
        have hny : ¬(G1.n + y2 < G1.n) := by omega
        have hby : G1.n + y2 < G1.n + G2.n := by omega
        simp [G, ikiBlokYapistir, hy1, hny, hby]
      have hseamX_RL : G.adj (G1.n + x2) x1 = true := by
        have hnx : ¬(G1.n + x2 < G1.n) := by omega
        have hbx : G1.n + x2 < G1.n + G2.n := by omega
        simp [G, ikiBlokYapistir, hnx, hbx, hx1]
      have hdisj : ∀ z : Nat, z ∈ p1 → z ∉ p2.reverse.map (G1.n + ·) := by
        intro z hz hm
        rcases List.mem_map.mp hm with ⟨_, _, rfl⟩
        have := hp1.2.2.2.2.1 _ hz; omega
      have hcat := concat_basitYol hp1G hp2rG hseamY_LR hdisj
      have hp1_ge2 : 2 ≤ p1.length := by
        cases p1 with
        | nil => exact absurd rfl hp1.1
        | cons a t =>
          cases t with
          | nil =>
            have hh := hp1.2.1; have hl := hp1.2.2.1
            simp at hh hl; exact absurd (hh.symm.trans hl) hxy1
          | cons _ _ => simp
      have hp2_ge2 : 2 ≤ p2.length := by
        cases p2 with
        | nil => exact absurd rfl hp2.1
        | cons a t =>
          cases t with
          | nil =>
            have hh := hp2.2.1; have hl := hp2.2.2.1
            simp at hh hl; exact absurd (hh.symm.trans hl) hxy2
          | cons _ _ => simp
      have hlen_ge4 : 4 ≤ p1.length + p2.length := by omega
      cases heq : p1 ++ p2.reverse.map (G1.n + ·) with
      | nil =>
        have hl := congrArg List.length heq
        rw [List.length_append, List.length_map, List.length_reverse] at hl
        change p1.length + p2.length = 0 at hl; omega
      | cons u rest1 =>
        cases rest1 with
        | nil =>
          have hl := congrArg List.length heq
          rw [List.length_append, List.length_map, List.length_reverse] at hl
          change p1.length + p2.length = 1 at hl; omega
        | cons v rest2 =>
          cases rest2 with
          | nil =>
            have hl := congrArg List.length heq
            rw [List.length_append, List.length_map, List.length_reverse] at hl
            change p1.length + p2.length = 2 at hl; omega
          | cons w rest3 =>
            have hu_eq : u = x1 := by
              have h1 := hcat.2.1; rw [heq] at h1; exact Option.some.inj h1
            have hgl_eq : (v :: w :: rest3).getLast (by simp) = G1.n + x2 := by
              have h1 := hcat.2.2.1
              rw [heq, List.getLast?_cons_cons, List.getLast?_eq_some_getLast (by simp)] at h1
              exact Option.some.inj h1
            refine ⟨u :: v :: w :: rest3,
              ⟨u, v, w, rest3, rfl, heq ▸ hcat.2.2.2.1, heq ▸ hcat.2.2.2.2.1,
                heq ▸ hcat.2.2.2.2.2, ?_⟩, ?_⟩
            · rw [hgl_eq, hu_eq]; exact hseamX_RL
            · have hlen_c := congrArg List.length heq
              rw [List.length_append, List.length_map, List.length_reverse] at hlen_c
              exact hlen_c.symm

/-! ### 7. Main Theorem -/

theorem kesimCekirdek : DereceYardimci → KesimCekirdek := fun hDY =>
  { basitYol_ters := fun _ _ _ _ hB h => basitYol_ters_p hB h
    basitYol_birlestir := basitYol_birlestir_p
    kutupIkiBaglantili_iff := kutupIkiBaglantili_iff_p
    halkaKapat_ikiBaglantili := halkaKapat_ikiBaglantili_p hDY
    ikiBlokYapistir_cevrim_iff := ikiBlokYapistir_cevrim_iff_p
    ikiBlokYapistir_sagYol_iff := ikiBlokYapistir_sagYol_iff_p
    ikiBlokYapistir_solYol_iff := ikiBlokYapistir_solYol_iff_p }
end Ortak

namespace P1
/-! ### Komşuluk tablosu ve temel doğrulayıcılar -/

private def komsuAl (tab : List (List Nat)) (u : Nat) : List Nat :=
  match tab.drop u with
  | ns :: _ => ns
  | [] => []

private def tabDogrula (G : Cizge) (tab : List (List Nat)) : Bool :=
  (List.range G.n).all fun u =>
    (List.range G.n).all fun v =>
      (komsuAl tab u).contains v == G.adj u v

private theorem tabDogrula_mem_iff
    {G : Cizge} {tab : List (List Nat)}
    (htab : tabDogrula G tab = true)
    {u v : Nat} (hu : u < G.n) (hv : v < G.n) :
    v ∈ komsuAl tab u ↔ G.adj u v = true := by
  have h1 := List.all_eq_true.mp htab u (List.mem_range.mpr hu)
  have h2 := List.all_eq_true.mp h1 v (List.mem_range.mpr hv)
  have h3 : (komsuAl tab u).contains v = G.adj u v := beq_iff_eq.mp h2
  rw [← h3]
  simp

private theorem tabDogrula_adj_mem
    {G : Cizge} {tab : List (List Nat)}
    (hbasit : Basit G) (htab : tabDogrula G tab = true)
    {u v : Nat} (hadj : G.adj u v = true) :
    v ∈ komsuAl tab u := by
  have ⟨hu, hv⟩ := hbasit.2.2 u v hadj
  exact (tabDogrula_mem_iff htab hu hv).mpr hadj

private theorem tabDogrula_mem_adj
    {G : Cizge} {tab : List (List Nat)}
    (htab : tabDogrula G tab = true)
    {u v : Nat} (hu : u < G.n) (hv : v < G.n) (hmem : v ∈ komsuAl tab u) :
    G.adj u v = true :=
  (tabDogrula_mem_iff htab hu hv).mp hmem

private def listeNodup : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && listeNodup xs

private theorem listeNodup_sound : ∀ (vs : List Nat), listeNodup vs = true → vs.Nodup
  | [], _ => List.Pairwise.nil
  | x :: xs, h => by
    simp only [listeNodup, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.Pairwise.cons ?_ (listeNodup_sound xs h.2)
    intro y hy hxy
    subst hxy
    have hc : xs.contains x = true := by simp [hy]
    rw [hc] at h
    exact Bool.noConfusion h.1

private def zincirDogrulaTab (tab : List (List Nat)) : List Nat → Bool
  | [] => true
  | [_] => true
  | u :: v :: rest => (komsuAl tab u).contains v && zincirDogrulaTab tab (v :: rest)

private theorem zincirDogrulaTab_sound
    {G : Cizge} {tab : List (List Nat)}
    (htab : tabDogrula G tab = true) :
    ∀ (vs : List Nat),
      (∀ u ∈ vs, u < G.n) →
      zincirDogrulaTab tab vs = true →
      ZincirKomsu G vs
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | u :: v :: rest, hlt, h => by
    simp only [zincirDogrulaTab, Bool.and_eq_true] at h
    have hu : u < G.n := hlt u (by simp)
    have hv : v < G.n := hlt v (by simp)
    have hmem : v ∈ komsuAl tab u := by simpa [List.contains_iff_mem] using h.1
    refine ⟨tabDogrula_mem_adj htab hu hv hmem, ?_⟩
    exact zincirDogrulaTab_sound htab (v :: rest)
      (fun w hw => hlt w (List.mem_cons_of_mem u hw)) h.2

private def basitYolDogrulaTab (G : Cizge) (tab : List (List Nat)) (x y : Nat) (vs : List Nat) : Bool :=
  match vs with
  | [] => false
  | h :: _ =>
    (h == x) &&
    (vs.getLast? == some y) &&
    listeNodup vs &&
    vs.all (fun u => decide (u < G.n)) &&
    zincirDogrulaTab tab vs

private theorem basitYolDogrulaTab_sound
    {G : Cizge} {tab : List (List Nat)}
    (htab : tabDogrula G tab = true)
    {x y : Nat} {vs : List Nat}
    (h : basitYolDogrulaTab G tab x y vs = true) :
    BasitYol G x y vs := by
  cases vs with
  | nil => simp [basitYolDogrulaTab] at h
  | cons a rest =>
    simp only [basitYolDogrulaTab, Bool.and_eq_true, beq_iff_eq] at h
    have hlt : ∀ u ∈ (a :: rest), u < G.n := by
      intro u hu
      exact of_decide_eq_true (List.all_eq_true.mp h.1.2 u hu)
    refine ⟨by simp, ?_, h.1.1.1.2, listeNodup_sound (a :: rest) h.1.1.2, hlt,
            zincirDogrulaTab_sound htab (a :: rest) hlt h.2⟩
    simp [h.1.1.1.1]

private def basitCevrimDogrulaTab (G : Cizge) (tab : List (List Nat)) (vs : List Nat) : Bool :=
  match vs with
  | u :: v :: w :: rest =>
    listeNodup vs &&
    vs.all (fun z => decide (z < G.n)) &&
    zincirDogrulaTab tab vs &&
    (komsuAl tab ((v :: w :: rest).getLast (by simp))).contains u
  | _ => false

private theorem basitCevrimDogrulaTab_sound
    {G : Cizge} {tab : List (List Nat)}
    (htab : tabDogrula G tab = true)
    {vs : List Nat}
    (h : basitCevrimDogrulaTab G tab vs = true) :
    BasitCevrim G vs := by
  cases vs with
  | nil => simp [basitCevrimDogrulaTab] at h
  | cons u r1 =>
    cases r1 with
    | nil => simp [basitCevrimDogrulaTab] at h
    | cons v r2 =>
      cases r2 with
      | nil => simp [basitCevrimDogrulaTab] at h
      | cons w rest =>
        simp only [basitCevrimDogrulaTab, Bool.and_eq_true] at h
        have hlt : ∀ z ∈ (u :: v :: w :: rest), z < G.n := by
          intro z hz
          exact of_decide_eq_true (List.all_eq_true.mp h.1.1.2 z hz)
        have hu : u < G.n := hlt u (by simp)
        have hlast_mem : (v :: w :: rest).getLast (by simp) ∈ (u :: v :: w :: rest) :=
          List.mem_cons_of_mem u (List.getLast_mem (by simp))
        have hlast_lt : (v :: w :: rest).getLast (by simp) < G.n := hlt _ hlast_mem
        have hmem : u ∈ komsuAl tab ((v :: w :: rest).getLast (by simp)) := by
          simpa [List.contains_iff_mem] using h.2
        exact ⟨u, v, w, rest, rfl, listeNodup_sound _ h.1.1.1, hlt,
               zincirDogrulaTab_sound htab _ hlt h.1.2,
               tabDogrula_mem_adj htab hlast_lt hu hmem⟩

/-! ### Güvercin yuvası sınırı -/

private theorem nodup_lt_length_le :
    ∀ (n : Nat) (vs : List Nat),
      vs.Nodup → (∀ u ∈ vs, u < n) → vs.length ≤ n
  | 0, [], _, _ => Nat.le_refl 0
  | 0, u :: _, _, hlt => False.elim (Nat.not_lt_zero u (hlt u (by simp)))
  | n + 1, vs, hnd, hlt => by
    by_cases hmem : n ∈ vs
    · have hnd' : (vs.erase n).Nodup := hnd.erase n
      have hlt' : ∀ u ∈ vs.erase n, u < n := by
        intro u hu
        have hne : u ≠ n := fun heq => by
          subst heq
          exact (hnd.not_mem_erase) hu
        have hu_orig : u ∈ vs := List.mem_of_mem_erase hu
        exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (hlt u hu_orig)) hne
      have hih := nodup_lt_length_le n (vs.erase n) hnd' hlt'
      have hlen : (vs.erase n).length = vs.length - 1 := List.length_erase_of_mem hmem
      have hpos : 0 < vs.length := List.length_pos_of_mem hmem
      omega
    · have hlt' : ∀ u ∈ vs, u < n := by
        intro u hu
        have hne : u ≠ n := fun heq => hmem (heq ▸ hu)
        exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (hlt u hu)) hne
      exact Nat.le_trans (nodup_lt_length_le n vs hnd hlt') (Nat.le_succ n)

/-! ### Kutup 2-bağlantılılık doğrulayıcısı -/

private def kutupYolTara (tab : List (List Nat)) (x y z : Nat)
    (recBul : Nat → List Nat → Option (List Nat)) (u : Nat) (gor : List Nat) :
    List Nat → Option (List Nat)
  | [] => none
  | w :: ws =>
    if w == z || gor.contains w then
      kutupYolTara tab x y z recBul u gor ws
    else
      match recBul w (w :: gor) with
      | some p => some (u :: p)
      | none => kutupYolTara tab x y z recBul u gor ws

private def kutupYolBul (tab : List (List Nat)) (x y z : Nat) :
    Nat → Nat → List Nat → Option (List Nat)
  | fuel, u, gor =>
    if u == x || u == y then some [u]
    else match fuel with
      | 0 => none
      | f + 1 =>
        kutupYolTara tab x y z (kutupYolBul tab x y z f) u gor (komsuAl tab u)

private def kutupTumDogrula (G : Cizge) (tab : List (List Nat)) (x y : Nat) : Bool :=
  (List.range (G.n + 1)).all fun z =>
    (List.range G.n).all fun u =>
      if u == z then true
      else match kutupYolBul tab x y z G.n u [u] with
        | none => false
        | some vs =>
          match vs.getLast? with
          | none => false
          | some t =>
            (t == x || t == y) && (t != z) && !(vs.contains z) &&
            basitYolDogrulaTab G tab u t vs

private theorem kutupTumDogrula_sound
    {G : Cizge} {tab : List (List Nat)} {x y : Nat}
    (htab : tabDogrula G tab = true)
    (h : kutupTumDogrula G tab x y = true) :
    ∀ z u : Nat, u < G.n → u ≠ z →
      ∃ t : Nat, (t = x ∨ t = y) ∧ t ≠ z ∧ ∃ vs : List Nat, BasitYol G u t vs ∧ z ∉ vs := by
  intro z u hu huz
  by_cases hz : z < G.n
  · have hz1 := List.all_eq_true.mp h z (List.mem_range.mpr (Nat.lt_succ_of_lt hz))
    have hu1 := List.all_eq_true.mp hz1 u (List.mem_range.mpr hu)
    have hne : (u == z) = false := beq_false_of_ne huz
    rw [hne] at hu1
    cases hbul : kutupYolBul tab x y z G.n u [u] with
    | none => simp [hbul] at hu1
    | some vs =>
      cases hlast : vs.getLast? with
      | none => simp [hbul, hlast] at hu1
      | some t =>
        simp only [hbul, hlast, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
                   Bool.or_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at hu1
        have hnotmem : z ∉ vs := by
          intro hm
          have hc : vs.contains z = true := by simp [hm]
          rw [hc] at hu1
          exact Bool.noConfusion hu1.1.2
        exact ⟨t, hu1.1.1.1, hu1.1.1.2, vs, basitYolDogrulaTab_sound htab hu1.2, hnotmem⟩
  · have hz1 := List.all_eq_true.mp h G.n (List.mem_range.mpr (Nat.lt_succ_self G.n))
    have hu1 := List.all_eq_true.mp hz1 u (List.mem_range.mpr hu)
    have hne : (u == G.n) = false := beq_false_of_ne (Nat.ne_of_lt hu)
    rw [hne] at hu1
    cases hbul : kutupYolBul tab x y G.n G.n u [u] with
    | none => simp [hbul] at hu1
    | some vs =>
      cases hlast : vs.getLast? with
      | none => simp [hbul, hlast] at hu1
      | some t =>
        simp only [hbul, hlast, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
                   Bool.or_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at hu1
        have hyol : BasitYol G u t vs := basitYolDogrulaTab_sound htab hu1.2
        have hnotmem : z ∉ vs := fun hm => hz (hyol.2.2.2.2.1 z hm)
        have ht_lt : t < G.n := hyol.2.2.2.2.1 t (List.mem_of_getLast? hyol.2.2.1)
        exact ⟨t, hu1.1.1.1, fun heq => hz (heq ▸ ht_lt), vs, hyol, hnotmem⟩

/-! ### Yol uzunlukları tamlık doğrulayıcısı (Tahsisatsız DFS) -/

private def yolTumuUygun (tab : List (List Nat)) (ok : Nat → Bool) :
    Nat → Nat → Nat → Nat → List Nat → Bool
  | fuel, u, hedef, len, gor =>
    if u == hedef then ok len
    else match fuel with
      | 0 => true
      | f + 1 =>
        (komsuAl tab u).all fun w =>
          if gor.contains w then true
          else yolTumuUygun tab ok f w hedef (len + 1) (w :: gor)

private theorem yolTumuUygun_dogru
    {G : Cizge} {tab : List (List Nat)} {ok : Nat → Bool}
    (hbasit : Basit G) (htab : tabDogrula G tab = true) :
    ∀ (fuel : Nat) (u hedef len : Nat) (rest gor : List Nat),
      (u :: rest).Nodup →
      (u :: rest).getLast? = some hedef →
      ZincirKomsu G (u :: rest) →
      (∀ w ∈ rest, w ∉ gor) →
      rest.length ≤ fuel →
      yolTumuUygun tab ok fuel u hedef len gor = true →
      ok (len + rest.length) = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro u hedef len rest gor _ hlast _ _ hlen hok
    have hr : rest = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hr
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hlast
    simpa [yolTumuUygun] using hok
  | succ f ih =>
    intro u hedef len rest gor hnd hlast hzk hdisj hlen hok
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      simpa [yolTumuUygun] using hok
    | cons w rest' =>
      have hne : u ≠ hedef := by
        intro heq
        subst heq
        have hmem_last : u ∈ (w :: rest') := by
          have : (w :: rest').getLast? = some u := by simpa using hlast
          exact List.mem_of_getLast? this
        exact (List.nodup_cons.mp hnd).1 hmem_last
      have hbeq : (u == hedef) = false := beq_false_of_ne hne
      simp only [yolTumuUygun, hbeq, Bool.false_eq_true, ↓reduceIte] at hok
      have hmem_w : w ∈ komsuAl tab u := tabDogrula_adj_mem hbasit htab hzk.1
      have hbranch := List.all_eq_true.mp hok w hmem_w
      have hw_not_gor : w ∉ gor := hdisj w (by simp)
      have hc : gor.contains w = false := by
        cases h : gor.contains w with
        | false => rfl
        | true => exact False.elim (hw_not_gor (by simpa [List.contains_iff_mem] using h))
      rw [hc] at hbranch
      have hnd' : (w :: rest').Nodup := (List.nodup_cons.mp hnd).2
      have hlast' : (w :: rest').getLast? = some hedef := by simpa using hlast
      have hdisj' : ∀ z ∈ rest', z ∉ (w :: gor) := by
        intro z hz hm
        cases List.mem_cons.mp hm with
        | inl heq =>
          subst heq
          exact (List.nodup_cons.mp hnd').1 hz
        | inr hmg =>
          exact hdisj z (List.mem_cons_of_mem w hz) hmg
      have hlen' : rest'.length ≤ f := Nat.le_of_succ_le_succ hlen
      have hres := ih w hedef (len + 1) rest' (w :: gor) hnd' hlast' hzk.2 hdisj' hlen' hbranch
      have harith : len + 1 + rest'.length = len + (w :: rest').length := by simp; omega
      rwa [harith] at hres

/-! ### Çevrim döndürme ve tamlık doğrulayıcısı (Tahsisatsız DFS) -/

private theorem zincirKomsu_append_singleton
    {G : Cizge} : ∀ (xs : List Nat) (a : Nat) (hne : xs ≠ []),
      ZincirKomsu G xs → G.adj (xs.getLast hne) a = true → ZincirKomsu G (xs ++ [a])
  | [], _, hne, _, _ => False.elim (hne rfl)
  | [u], a, _, _, hadj => ⟨hadj, trivial⟩
  | u :: v :: rest, a, _, hzk, hadj =>
    ⟨hzk.1, zincirKomsu_append_singleton (v :: rest) a (by simp) hzk.2 (by simpa using hadj)⟩

private theorem basitCevrim_dondur1
    {G : Cizge} {u v w : Nat} {rest : List Nat}
    (h : BasitCevrim G (u :: v :: w :: rest)) :
    BasitCevrim G ((v :: w :: rest) ++ [u]) ∧ ((v :: w :: rest) ++ [u]).length = (u :: v :: w :: rest).length := by
  obtain ⟨u', v', w', rest', heq, hnd, hlt, hzk, hclose⟩ := h
  simp only [List.cons.injEq] at heq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
  constructor
  · refine ⟨v, w, (rest ++ [u]).head (by simp), (rest ++ [u]).tail, ?_, ?_, ?_, ?_, ?_⟩
    · cases rest with
      | nil => simp
      | cons r rs => simp
    · rw [List.nodup_append]
      refine ⟨(List.nodup_cons.mp hnd).2, List.pairwise_singleton _ u, ?_⟩
      intro a ha b hb hab
      simp only [List.mem_singleton] at hb
      subst hb
      subst hab
      exact (List.nodup_cons.mp hnd).1 ha
    · intro z hz
      simp only [List.mem_append, List.mem_singleton] at hz
      cases hz with
      | inl hm => exact hlt z (List.mem_cons_of_mem u hm)
      | inr heq => subst heq; exact hlt z (by simp)
    · exact zincirKomsu_append_singleton (v :: w :: rest) u (by simp) hzk.2 hclose
    · have hget : (w :: (rest ++ [u]).head (by simp) :: (rest ++ [u]).tail).getLast (by simp) = u := by
        cases rest with
        | nil => simp
        | cons r rs =>
          have h1 : ∀ (xs : List Nat), (xs ++ [u]).getLast (by simp) = u := by
            intro xs
            induction xs with
            | nil => simp
            | cons a as ih =>
              simp only [List.cons_append]
              rw [List.getLast_cons (by simp)]
              exact ih
          simp only [List.cons_append, List.head_cons, List.tail_cons]
          exact h1 (w :: r :: rs)
      rw [hget]
      exact hzk.1
  · simp

private theorem liste_min : ∀ (vs : List Nat), vs ≠ [] → ∃ s : Nat, s ∈ vs ∧ ∀ w ∈ vs, s ≤ w
  | [], h => False.elim (h rfl)
  | [a], _ => ⟨a, by simp, fun w hw => by simp only [List.mem_singleton] at hw; omega⟩
  | a :: b :: rest, _ => by
    obtain ⟨m, hm, hmin⟩ := liste_min (b :: rest) (by simp)
    by_cases hle : a ≤ m
    · refine ⟨a, by simp, ?_⟩
      intro w hw
      cases List.mem_cons.mp hw with
      | inl heq => omega
      | inr hmr => exact Nat.le_trans hle (hmin w hmr)
    · refine ⟨m, List.mem_cons_of_mem a hm, ?_⟩
      intro w hw
      cases List.mem_cons.mp hw with
      | inl heq => omega
      | inr hmr => exact hmin w hmr

private theorem basitCevrim_min_dondur_aux
    {G : Cizge} : ∀ (k : Nat) (pre : List Nat) (s : Nat) (post : List Nat),
      pre.length = k →
      BasitCevrim G (pre ++ s :: post) →
      ∃ tail : List Nat, BasitCevrim G (s :: tail) ∧ (s :: tail).length = (pre ++ s :: post).length ∧
        (∀ w ∈ tail, w ∈ pre ++ post)
  | 0, [], s, post, _, hc =>
    ⟨post, hc, rfl, fun _ hw => hw⟩
  | k + 1, a :: pre', s, post, hlen, hc => by
    obtain ⟨u, v, w, rest, heq, hnd, hlt, hzk, hclose⟩ := hc
    have hcons : a :: (pre' ++ s :: post) = u :: v :: w :: rest := by simpa using heq
    have hmatch : u = a ∧ v :: w :: rest = pre' ++ s :: post := by
      simpa [List.cons.injEq] using hcons.symm
    have hc_u : BasitCevrim G (u :: v :: w :: rest) :=
      ⟨u, v, w, rest, rfl, heq ▸ hnd, heq ▸ hlt, heq ▸ hzk, hclose⟩
    obtain ⟨hc1, _⟩ := basitCevrim_dondur1 hc_u
    have hc_rot : BasitCevrim G (pre' ++ s :: (post ++ [a])) := by
      have hvw : (v :: w :: rest) ++ [u] = pre' ++ s :: (post ++ [a]) := by
        rw [hmatch.1, hmatch.2]; simp [List.append_assoc]
      rwa [hvw] at hc1
    have hpre_len : pre'.length = k := Nat.succ.inj hlen
    obtain ⟨tail, ht_c, ht_len, ht_mem⟩ := basitCevrim_min_dondur_aux k pre' s (post ++ [a]) hpre_len hc_rot
    refine ⟨tail, ht_c, ?_, ?_⟩
    · rw [ht_len]
      simp [List.length_append]
      omega
    · intro x hx
      have hxm := ht_mem x hx
      simp only [List.mem_append, List.mem_singleton] at hxm ⊢
      cases hxm with
      | inl hp => exact Or.inl (List.mem_cons_of_mem a hp)
      | inr hq =>
        cases hq with
        | inl hpost => exact Or.inr hpost
        | inr ha => exact Or.inl (by simp [ha])

private theorem basitCevrim_min_dondur
    {G : Cizge} {vs : List Nat} (hc : BasitCevrim G vs) :
    ∃ (s : Nat) (tail : List Nat),
      BasitCevrim G (s :: tail) ∧ (s :: tail).length = vs.length ∧ ∀ w ∈ tail, s < w := by
  have hne : vs ≠ [] := by
    obtain ⟨u, v, w, rest, rfl, _⟩ := hc
    simp
  obtain ⟨s, hs_mem, hs_min⟩ := liste_min vs hne
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hs_mem
  have hc_split : BasitCevrim G (pre ++ s :: post) := hsplit ▸ hc
  obtain ⟨tail, ht_c, ht_len, ht_mem⟩ := basitCevrim_min_dondur_aux pre.length pre s post rfl hc_split
  refine ⟨s, tail, ht_c, hsplit ▸ ht_len, ?_⟩
  intro w hw
  have hnd : (s :: tail).Nodup := by
    obtain ⟨_, _, _, _, heq, hnd, _⟩ := ht_c
    exact hnd
  have hne_sw : w ≠ s := fun heq => by
    subst heq
    exact (List.nodup_cons.mp hnd).1 hw
  have hw_orig : w ∈ vs := by
    rw [hsplit]
    have hm := ht_mem w hw
    simp only [List.mem_append] at hm ⊢
    cases hm with
    | inl hp => exact Or.inl hp
    | inr hq => exact Or.inr (List.mem_cons_of_mem s hq)
  exact Nat.lt_of_le_of_ne (hs_min w hw_orig) hne_sw.symm

private def cevrimTumuUygun (tab : List (List Nat)) (ok : Nat → Bool) (s : Nat) :
    Nat → Nat → Nat → List Nat → Bool
  | fuel, u, len, gor =>
    (if len ≥ 3 && (komsuAl tab u).contains s then ok len else true) &&
    match fuel with
    | 0 => true
    | f + 1 =>
      (komsuAl tab u).all fun w =>
        if w <= s || gor.contains w then true
        else cevrimTumuUygun tab ok s f w (len + 1) (w :: gor)

private def tumCevrimlerUygun (G : Cizge) (tab : List (List Nat)) (ok : Nat → Bool) : Bool :=
  (List.range G.n).all fun s =>
    cevrimTumuUygun tab ok s (G.n - 1) s 1 [s]

private theorem cevrimTumuUygun_dogru
    {G : Cizge} {tab : List (List Nat)} {ok : Nat → Bool} {s : Nat}
    (hbasit : Basit G) (htab : tabDogrula G tab = true) :
    ∀ (fuel : Nat) (u len : Nat) (rest gor : List Nat),
      (u :: rest).Nodup →
      ZincirKomsu G (u :: rest) →
      (∀ w ∈ rest, s < w ∧ w ∉ gor) →
      rest.length ≤ fuel →
      len + rest.length ≥ 3 →
      G.adj ((u :: rest).getLast (by simp)) s = true →
      cevrimTumuUygun tab ok s fuel u len gor = true →
      ok (len + rest.length) = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro u len rest gor _ _ _ hlen hge hclose hok
    have hr : rest = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hr
    simp only [List.getLast_singleton] at hclose
    have hmem_s : s ∈ komsuAl tab u := tabDogrula_adj_mem hbasit htab hclose
    have hge3 : len ≥ 3 := by simpa using hge
    simp only [cevrimTumuUygun, Bool.and_eq_true] at hok
    simpa [hge3, hmem_s] using hok.1
  | succ f ih =>
    intro u len rest gor hnd hzk hcond hlen hge hclose hok
    cases rest with
    | nil =>
      simp only [List.getLast_singleton] at hclose
      have hmem_s : s ∈ komsuAl tab u := tabDogrula_adj_mem hbasit htab hclose
      have hge3 : len ≥ 3 := by simpa using hge
      simp only [cevrimTumuUygun, Bool.and_eq_true] at hok
      simpa [hge3, hmem_s] using hok.1
    | cons w rest' =>
      simp only [cevrimTumuUygun, Bool.and_eq_true] at hok
      have hmem_w : w ∈ komsuAl tab u := tabDogrula_adj_mem hbasit htab hzk.1
      have hbranch := List.all_eq_true.mp hok.2 w hmem_w
      have ⟨hw_gt, hw_not_gor⟩ := hcond w (by simp)
      have hle_f : (decide (w ≤ s)) = false := decide_eq_false (Nat.not_le_of_gt hw_gt)
      have hgor_f : gor.contains w = false := by
        cases h : gor.contains w with
        | false => rfl
        | true => exact False.elim (hw_not_gor (by simpa [List.contains_iff_mem] using h))
      rw [hle_f, hgor_f] at hbranch
      simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hbranch
      have hnd' : (w :: rest').Nodup := (List.nodup_cons.mp hnd).2
      have hcond' : ∀ z ∈ rest', s < z ∧ z ∉ (w :: gor) := by
        intro z hz
        have ⟨hz_gt, hz_ng⟩ := hcond z (List.mem_cons_of_mem w hz)
        refine ⟨hz_gt, ?_⟩
        intro hm
        cases List.mem_cons.mp hm with
        | inl heq => subst heq; exact (List.nodup_cons.mp hnd').1 hz
        | inr hmg => exact hz_ng hmg
      have hlen' : rest'.length ≤ f := Nat.le_of_succ_le_succ hlen
      have hge' : (len + 1) + rest'.length ≥ 3 := by simp at hge ⊢; omega
      have hclose' : G.adj ((w :: rest').getLast (by simp)) s = true := by simpa using hclose
      have hres := ih w (len + 1) rest' (w :: gor) hnd' hzk.2 hcond' hlen' hge' hclose' hbranch
      have harith : len + 1 + rest'.length = len + (w :: rest').length := by simp; omega
      rwa [harith] at hres

/-! ### Genel KapakImzaDogru kanıtlayıcı -/

private theorem kapakImzaDogru_kanit
    {K : SomutKapak} {S : Kapak}
    (hgk : GecerliKapak K)
    (kc : KesimCekirdek)
    (tab : List (List Nat))
    (pw cw : List (List Nat))
    (htab : tabDogrula K.g tab = true)
    (hkutup : kutupTumDogrula K.g tab K.x K.y = true)
    (hyol_tam : yolTumuUygun tab (fun l => S.P.contains l) (K.g.n - 1) K.x K.y 0 [K.x] = true)
    (hcev_tam : tumCevrimlerUygun K.g tab (fun l => S.C.contains l) = true)
    (hyol_wit : S.P.all (fun p => pw.any (fun vs => (vs.length == p + 1) && basitYolDogrulaTab K.g tab K.x K.y vs)) = true)
    (hcev_wit : S.C.all (fun c => cw.any (fun vs => (vs.length == c) && basitCevrimDogrulaTab K.g tab vs)) = true)
    (hp_ne : S.P ≠ []) :
    KapakImzaDogru K S := by
  have hbasit : Basit K.g := hgk.1
  have hx_lt : K.x < K.g.n := hgk.2.1
  have hy_lt : K.y < K.g.n := hgk.2.2.1
  have hxy_ne : K.x ≠ K.y := hgk.2.2.2.1
  have hp_sound : ∀ p ∈ S.P, ∃ vs : List Nat, BasitYol K.g K.x K.y vs ∧ vs.length = p + 1 := by
    intro p hp
    have h1 := List.all_eq_true.mp hyol_wit p hp
    obtain ⟨vs, _, hvs⟩ := List.any_eq_true.mp h1
    simp only [Bool.and_eq_true, beq_iff_eq] at hvs
    exact ⟨vs, basitYolDogrulaTab_sound htab hvs.2, hvs.1⟩
  have hiki : IkiBaglantili (kutupKapat K) := by
    rw [kc.kutupIkiBaglantili_iff K hbasit hx_lt hy_lt hxy_ne]
    refine ⟨?_, kutupTumDogrula_sound htab hkutup⟩
    cases hp0 : S.P with
    | nil => exact False.elim (hp_ne hp0)
    | cons p0 _ =>
      have hmem0 : p0 ∈ S.P := by simp [hp0]
      obtain ⟨vs, hyol, _⟩ := hp_sound p0 hmem0
      exact ⟨vs, hyol⟩
  have hP : ∀ p : Nat, (∃ vs : List Nat, BasitYol K.g K.x K.y vs ∧ vs.length = p + 1) ↔ p ∈ S.P := by
    intro p
    constructor
    · rintro ⟨vs, hyol, hlen⟩
      cases vs with
      | nil => exact False.elim (hyol.1 rfl)
      | cons a rest =>
        have ha : a = K.x := by
          have := hyol.2.1
          simp only [List.head?_cons, Option.some.injEq] at this
          exact this
        subst ha
        have hlen_le : (K.x :: rest).length ≤ K.g.n :=
          nodup_lt_length_le K.g.n (K.x :: rest) hyol.2.2.2.1 hyol.2.2.2.2.1
        have hrest_le : rest.length ≤ K.g.n - 1 := by simp at hlen_le; omega
        have hdisj : ∀ w ∈ rest, w ∉ [K.x] := by
          intro w hw hm
          simp only [List.mem_singleton] at hm
          subst hm
          exact (List.nodup_cons.mp hyol.2.2.2.1).1 hw
        have hok := yolTumuUygun_dogru hbasit htab (K.g.n - 1) K.x K.y 0 rest [K.x]
          hyol.2.2.2.1 hyol.2.2.1 hyol.2.2.2.2.2 hdisj hrest_le hyol_tam
        have hrlen : rest.length = p := by simp at hlen; omega
        simp only [Nat.zero_add, hrlen, List.contains_iff_mem] at hok
        exact hok
    · exact hp_sound p
  have hC : ∀ c : Nat, (∃ vs : List Nat, BasitCevrim K.g vs ∧ vs.length = c) ↔ c ∈ S.C := by
    intro c
    constructor
    · rintro ⟨vs, hcev, hlen⟩
      obtain ⟨s, tail, ht_c, ht_len, ht_gt⟩ := basitCevrim_min_dondur hcev
      obtain ⟨u, v, w, rest0, heq, hnd, hlt, hzk, hclose⟩ := ht_c
      have hpair : s = u ∧ tail = v :: w :: rest0 := by
        simpa [List.cons.injEq] using heq
      obtain ⟨rfl, rfl⟩ := hpair
      have hs_lt : s < K.g.n := hlt s (by simp)
      have hs_ok := List.all_eq_true.mp hcev_tam s (List.mem_range.mpr hs_lt)
      have hlen_le : (s :: v :: w :: rest0).length ≤ K.g.n :=
        nodup_lt_length_le K.g.n (s :: v :: w :: rest0) hnd hlt
      have hrest_le : (v :: w :: rest0).length ≤ K.g.n - 1 := by
        simp only [List.length_cons] at hlen_le ⊢; omega
      have hcond : ∀ z ∈ (v :: w :: rest0), s < z ∧ z ∉ [s] := by
        intro z hz
        refine ⟨ht_gt z hz, ?_⟩
        intro hm
        simp only [List.mem_singleton] at hm
        subst hm
        exact Nat.lt_irrefl z (ht_gt z hz)
      have hge3 : 1 + (v :: w :: rest0).length ≥ 3 := by simp; omega
      have hclose' : K.g.adj ((s :: v :: w :: rest0).getLast (by simp)) s = true := by
        simpa using hclose
      have hok := cevrimTumuUygun_dogru hbasit htab (K.g.n - 1) s 1 (v :: w :: rest0) [s]
        hnd hzk hcond hrest_le hge3 hclose' hs_ok
      have hclen : 1 + (v :: w :: rest0).length = c := by
        have : (s :: v :: w :: rest0).length = c := by rw [← hlen, ht_len]
        simp at this ⊢; omega
      simp only [hclen, List.contains_iff_mem] at hok
      exact hok
    · intro hc_mem
      have h1 := List.all_eq_true.mp hcev_wit c hc_mem
      obtain ⟨vs, _, hvs⟩ := List.any_eq_true.mp h1
      simp only [Bool.and_eq_true, beq_iff_eq] at hvs
      exact ⟨vs, basitCevrimDogrulaTab_sound htab hvs.2, hvs.1⟩
  exact ⟨hgk, hiki, hP, hC⟩

/-! ### 6 Somut Kapak Verileri -/

private def tab_elmas : List (List Nat) :=
  [[2, 3], [2, 3], [0, 1, 3], [0, 1, 2]]
private def pw_elmas : List (List Nat) :=
  [[0, 2, 1], [0, 2, 3, 1]]
private def cw_elmas : List (List Nat) :=
  [[0, 2, 3], [0, 2, 1, 3]]

private def tab_S8 : List (List Nat) :=
  [[6, 7], [4, 5, 6], [4, 5, 7], [6, 7], [1, 2, 5], [1, 2, 4], [0, 1, 3], [0, 2, 3]]
private def pw_S8 : List (List Nat) :=
  [[0, 6, 3], [0, 6, 1, 4, 2, 7, 3], [0, 6, 1, 4, 5, 2, 7, 3]]
private def cw_S8 : List (List Nat) :=
  [[1, 4, 5], [0, 6, 3, 7], [0, 6, 1, 4, 2, 7], [0, 6, 1, 4, 5, 2, 7]]

private def tab_H1 : List (List Nat) :=
  [[3, 5, 7], [4, 6, 9], [6, 7], [0, 5, 7], [1, 8, 9], [0, 3, 8], [1, 2, 9], [0, 2, 3], [4, 5], [1, 4, 6]]
private def pw_H1 : List (List Nat) :=
  [[2, 6, 1, 4, 8], [2, 6, 1, 9, 4, 8]]
private def cw_H1 : List (List Nat) :=
  [[0, 3, 5], [0, 5, 3, 7], [0, 5, 8, 4, 1, 6, 2, 7], [0, 3, 5, 8, 4, 1, 6, 2, 7], [0, 3, 5, 8, 4, 1, 9, 6, 2, 7]]

private def tab_kap10 : List (List Nat) :=
  [[5, 7], [4, 6, 9], [6, 7, 8], [5, 7], [1, 8, 9], [0, 3, 8], [1, 2, 9], [0, 2, 3], [2, 4, 5], [1, 4, 6]]
private def pw_kap10 : List (List Nat) :=
  [[0, 5, 3], [0, 5, 8, 2, 7, 3], [0, 5, 8, 4, 1, 6, 2, 7, 3], [0, 5, 8, 4, 1, 9, 6, 2, 7, 3]]
private def cw_kap10 : List (List Nat) :=
  [[1, 4, 9], [0, 5, 3, 7], [0, 5, 8, 2, 7], [1, 4, 8, 2, 6, 9], [0, 5, 8, 4, 1, 6, 2, 7], [0, 5, 8, 4, 1, 9, 6, 2, 7]]

private def tab_kap9a : List (List Nat) :=
  [[6, 8], [5, 7, 11], [7, 9, 10], [8, 9, 10], [6, 8], [1, 10, 11], [0, 4, 9], [1, 2, 11], [0, 3, 4], [2, 3, 6], [2, 3, 5], [1, 5, 7]]
private def pw_kap9a : List (List Nat) :=
  [[0, 6, 4], [0, 6, 9, 3, 8, 4], [0, 6, 9, 2, 10, 3, 8, 4], [0, 6, 9, 2, 7, 1, 5, 10, 3, 8, 4], [0, 6, 9, 2, 7, 1, 11, 5, 10, 3, 8, 4]]
private def cw_kap9a : List (List Nat) :=
  [[1, 5, 11], [0, 6, 4, 8], [0, 6, 9, 3, 8], [1, 5, 10, 2, 7, 11], [0, 6, 9, 2, 10, 3, 8], [1, 5, 10, 3, 9, 2, 7, 11], [0, 6, 9, 2, 7, 1, 5, 10, 3, 8], [0, 6, 9, 2, 7, 1, 11, 5, 10, 3, 8]]

private def tab_kap9b : List (List Nat) :=
  [[7, 8, 9], [7, 8, 9], [7, 9, 10], [8, 11], [10, 12, 13], [11, 12, 13], [11, 12, 13], [0, 1, 2], [0, 1, 3], [0, 1, 2], [2, 4], [3, 5, 6], [4, 5, 6], [4, 5, 6]]
private def pw_kap9b : List (List Nat) :=
  [[3, 8, 0, 7, 2, 10], [3, 8, 0, 7, 1, 9, 2, 10]]
private def cw_kap9b : List (List Nat) :=
  [[0, 7, 1, 8], [0, 7, 2, 9, 1, 8], [0, 7, 2, 10, 4, 12, 5, 11, 3, 8], [0, 7, 1, 8, 3, 11, 5, 12, 4, 10, 2, 9], [0, 7, 1, 8, 3, 11, 5, 12, 6, 13, 4, 10, 2, 9]]

/-! ### Ana Teorem: la05b1 -/

theorem la05b1 : Hedef_LA05b1 := by
  intro ha kc
  obtain ⟨hg_elmas, hg_S8, hg_H1, hg_kap10, hg_kap9a, hg_kap9b⟩ := ha.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact kapakImzaDogru_kanit hg_elmas kc tab_elmas pw_elmas cw_elmas
      rfl rfl rfl rfl rfl rfl (by simp [elmas])
  · exact kapakImzaDogru_kanit hg_S8 kc tab_S8 pw_S8 cw_S8
      rfl rfl rfl rfl rfl rfl (by simp [S8_kapak])
  · exact kapakImzaDogru_kanit hg_H1 kc tab_H1 pw_H1 cw_H1
      rfl rfl rfl rfl rfl rfl (by simp [H1])
  · exact kapakImzaDogru_kanit hg_kap10 kc tab_kap10 pw_kap10 cw_kap10
      rfl rfl rfl rfl rfl rfl (by simp [kap10])
  · exact kapakImzaDogru_kanit hg_kap9a kc tab_kap9a pw_kap9a cw_kap9a
      rfl rfl rfl rfl rfl rfl (by simp [kap9a])
  · exact kapakImzaDogru_kanit hg_kap9b kc tab_kap9b pw_kap9b cw_kap9b
      rfl rfl rfl rfl rfl rfl (by simp [kap9b])
end P1

namespace P2
/-! ### Common helpers -/

private theorem mem_ikiliToplam (xs ys : List Nat) (c l : Nat) :
    l ∈ ikiliToplam xs ys c ↔ ∃ x y : Nat, x ∈ xs ∧ y ∈ ys ∧ l = x + y + c := by
  induction xs with
  | nil => simp [ikiliToplam]
  | cons x xs ih =>
    simp only [ikiliToplam, List.mem_append, List.mem_map, ih, List.mem_cons]
    constructor
    · rintro (⟨y, hy, rfl⟩ | ⟨x', y, hx', hy, rfl⟩)
      · exact ⟨x, y, Or.inl rfl, hy, rfl⟩
      · exact ⟨x', y, Or.inr hx', hy, rfl⟩
    · rintro ⟨x', y, rfl | hx', hy, rfl⟩
      · exact Or.inl ⟨y, hy, rfl⟩
      · exact Or.inr ⟨x', y, hx', hy, rfl⟩

private theorem basitYol_len_ge_two {G : Cizge} {x y : Nat} {vs : List Nat}
    (h : BasitYol G x y vs) (hxy : x ≠ y) : 2 ≤ vs.length := by
  obtain ⟨hne, hhead, hlast, _, _, _⟩ := h
  match vs with
  | [] => exact (hne rfl).elim
  | [a] =>
    simp at hhead hlast
    exact (hxy (hhead.symm.trans hlast)).elim
  | _ :: _ :: _ => simp [List.length_cons]

private theorem mem_of_head? {α : Type} {xs : List α} {a : α}
    (h : xs.head? = some a) : a ∈ xs := by
  cases xs with
  | nil => simp at h
  | cons x rest =>
    simp at h
    exact h ▸ List.Mem.head _

private theorem mem_of_getLast? {α : Type} {xs : List α} {a : α}
    (h : xs.getLast? = some a) : a ∈ xs := by
  cases xs with
  | nil => simp at h
  | cons x rest =>
    have hne : x :: rest ≠ [] := by simp
    have hgl : (x :: rest).getLast hne = a := by
      simpa [List.getLast?_eq_some_getLast hne] using h
    exact hgl ▸ List.getLast_mem hne

private theorem basitYol_self_iff {G : Cizge} {a : Nat} {vs : List Nat} :
    BasitYol G a a vs ↔ (a < G.n ∧ vs = [a]) := by
  constructor
  · intro ⟨hne, hhead, hlast, hnd, hlt, _⟩
    match vs with
    | [] => exact (hne rfl).elim
    | [u] =>
      simp at hhead
      subst hhead
      exact ⟨hlt u (by simp), rfl⟩
    | u :: v :: rest =>
      simp at hhead
      subst hhead
      have hnd_cons := List.nodup_cons.mp hnd
      have hgl : (v :: rest).getLast? = some u := by simpa using hlast
      have hmem : u ∈ v :: rest := mem_of_getLast? hgl
      exact (hnd_cons.1 hmem).elim
  · rintro ⟨ha, rfl⟩
    exact ⟨by simp, rfl, rfl, by simp, fun u hu => by simp at hu; exact hu ▸ ha, trivial⟩

private theorem basitYol_edge {G : Cizge} {u v : Nat}
    (hadj : G.adj u v = true) (hu : u < G.n) (hv : v < G.n) (huv : u ≠ v) :
    BasitYol G u v [u, v] := by
  refine ⟨by simp, rfl, rfl, ?_, ?_, ⟨hadj, trivial⟩⟩
  · simp [huv]
  · intro w hw
    simp at hw
    rcases hw with rfl | rfl
    · exact hu
    · exact hv

private theorem basitYol_singleton {G : Cizge} {u : Nat} (hu : u < G.n) :
    BasitYol G u u [u] :=
  basitYol_self_iff.mpr ⟨hu, rfl⟩

/-! ### Lifting paths through `ikiBlokYapistir` -/

private theorem zincir_lift_left {G1 G2 : Cizge} {x1 y1 x2 y2 : Nat} :
    ∀ {vs : List Nat}, (∀ u : Nat, u ∈ vs → u < G1.n) → ZincirKomsu G1 vs →
      ZincirKomsu (ikiBlokYapistir G1 G2 x1 y1 x2 y2) vs
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | u :: v :: rest, hlt, ⟨huv, hrest⟩ => by
    have hu : u < G1.n := hlt u (by simp)
    have hv : v < G1.n := hlt v (by simp)
    refine ⟨?_, zincir_lift_left (fun w hw => hlt w (by simp [hw])) hrest⟩
    simp [ikiBlokYapistir, hu, hv, huv]

private theorem basitYol_lift_left {G1 G2 : Cizge} {x1 y1 x2 y2 a b : Nat} {vs : List Nat}
    (h : BasitYol G1 a b vs) :
    BasitYol (ikiBlokYapistir G1 G2 x1 y1 x2 y2) a b vs := by
  obtain ⟨hne, hhead, hlast, hnd, hlt, hzk⟩ := h
  refine ⟨hne, hhead, hlast, hnd, ?_, zincir_lift_left hlt hzk⟩
  intro u hu
  have h1 := hlt u hu
  change u < G1.n + G2.n
  omega

private theorem zincir_lift_right {G1 G2 : Cizge} {x1 y1 x2 y2 : Nat} :
    ∀ {vs : List Nat}, (∀ u : Nat, u ∈ vs → u < G2.n) → ZincirKomsu G2 vs →
      ZincirKomsu (ikiBlokYapistir G1 G2 x1 y1 x2 y2) (vs.map (G1.n + ·))
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | u :: v :: rest, hlt, ⟨huv, hrest⟩ => by
    have hu : u < G2.n := hlt u (by simp)
    have hv : v < G2.n := hlt v (by simp)
    refine ⟨?_, zincir_lift_right (fun w hw => hlt w (by simp [hw])) hrest⟩
    have h1 : ¬ (G1.n + u < G1.n) := by omega
    have h2 : G1.n + u < G1.n + G2.n := by omega
    have h3 : ¬ (G1.n + v < G1.n) := by omega
    have h4 : G1.n + v < G1.n + G2.n := by omega
    simp [ikiBlokYapistir, h1, h2, h3, h4, huv]

private theorem getLast?_map_of_ne_nil {α β : Type} (f : α → β) :
    ∀ {xs : List α}, xs ≠ [] → (xs.map f).getLast? = xs.getLast?.map f
  | [], h => (h rfl).elim
  | [_], _ => rfl
  | _ :: y :: rest, _ => by
    simpa [List.getLast?] using getLast?_map_of_ne_nil f (xs := y :: rest) (by simp)

private theorem basitYol_lift_right {G1 G2 : Cizge} {x1 y1 x2 y2 a b : Nat} {vs : List Nat}
    (h : BasitYol G2 a b vs) :
    BasitYol (ikiBlokYapistir G1 G2 x1 y1 x2 y2) (G1.n + a) (G1.n + b) (vs.map (G1.n + ·)) := by
  obtain ⟨hne, hhead, hlast, hnd, hlt, hzk⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, zincir_lift_right hlt hzk⟩
  · intro he
    exact hne (List.map_eq_nil_iff.mp he)
  · cases vs with
    | nil => exact (hne rfl).elim
    | cons u rest =>
      simp at hhead
      subst hhead
      simp
  · rw [getLast?_map_of_ne_nil _ hne, hlast]
    rfl
  · exact List.Pairwise.map (G1.n + ·) (fun _ _ hne heq => hne (by omega)) hnd
  · intro u hu
    rcases List.mem_map.mp hu with ⟨w, hw, rfl⟩
    have h1 := hlt w hw
    change G1.n + w < G1.n + G2.n
    omega

/-! ### Path helpers for `KutupIkiBaglantili` -/

private theorem kutup_reach_x (kc : KesimCekirdek) {K : SomutKapak}
    (hB : Basit K.g) (hKutup : KutupIkiBaglantili K) {u : Nat} (hu : u < K.g.n) :
    ∃ p : List Nat, BasitYol K.g u K.x p := by
  by_cases huy : u = K.y
  · subst huy
    obtain ⟨p, hp⟩ := hKutup.1
    exact ⟨p.reverse, kc.basitYol_ters K.g K.x K.y p hB hp⟩
  · obtain ⟨t, ht, hty, p, hp, _⟩ := hKutup.2 K.y u hu huy
    rcases ht with rfl | rfl
    · exact ⟨p, hp⟩
    · exact (hty rfl).elim

private theorem kutup_reach_y {K : SomutKapak}
    (hKutup : KutupIkiBaglantili K) {u : Nat} (hu : u < K.g.n) :
    ∃ p : List Nat, BasitYol K.g u K.y p := by
  by_cases hux : u = K.x
  · subst hux
    exact hKutup.1
  · obtain ⟨t, ht, htx, p, hp, _⟩ := hKutup.2 K.x u hu hux
    rcases ht with rfl | rfl
    · exact (htx rfl).elim
    · exact ⟨p, hp⟩

private theorem join_paths (kc : KesimCekirdek) {G : Cizge} {a b c z : Nat}
    {p1 p2 : List Nat} (hB : Basit G)
    (hp1 : BasitYol G a b p1) (hz1 : z ∉ p1)
    (hp2 : BasitYol G b c p2) (hz2 : z ∉ p2) :
    ∃ p : List Nat, BasitYol G a c p ∧ z ∉ p :=
  kc.basitYol_birlestir G a b c z p1 p2 hB hp1 hz1 hp2 hz2

private theorem not_mem_of_lt {vs : List Nat} {n z : Nat}
    (hlt : ∀ u : Nat, u ∈ vs → u < n) (hz : n ≤ z) : z ∉ vs := by
  intro hmem
  have := hlt z hmem
  omega

private theorem not_mem_pair {a b z : Nat} (ha : a ≠ z) (hb : b ≠ z) : z ∉ [a, b] := by
  simp [ha.symm, hb.symm]

/-! ### `bosIkiBlok` and `rBlok` facts -/

private theorem bos_no_cevrim {vs : List Nat} : BasitCevrim bosIkiBlok vs → False := by
  rintro ⟨u, v, w, rest, rfl, _, _, ⟨huv, _⟩, _⟩
  simp [bosIkiBlok] at huv

private theorem bos_no_yol_01 {vs : List Nat} : BasitYol bosIkiBlok 0 1 vs → False := by
  rintro ⟨hne, hhead, hlast, _, _, hzk⟩
  match vs with
  | [] => exact hne rfl
  | [a] =>
    simp at hhead hlast
    omega
  | _ :: _ :: _ =>
    simp [bosIkiBlok, ZincirKomsu] at hzk

private theorem rBlok_adj_true (u v : Nat) :
    rBlok.adj u v = true ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
  simp [rBlok, kenarListesinden]
  omega

private theorem rBlok_no_cevrim {vs : List Nat} : BasitCevrim rBlok vs → False := by
  rintro ⟨u, v, w, rest, rfl, hnd, hlt, _, _⟩
  have hu : u < 2 := hlt u (by simp)
  have hv : v < 2 := hlt v (by simp)
  have hw : w < 2 := hlt w (by simp)
  have h1 : u ≠ v := fun h => by
    have := List.nodup_cons.mp hnd
    exact this.1 (by simp [h])
  have h2 : u ≠ w := fun h => by
    have := List.nodup_cons.mp hnd
    exact this.1 (by simp [h])
  have h3 : v ≠ w := fun h => by
    have := List.nodup_cons.mp (List.nodup_cons.mp hnd).2
    exact this.1 (by simp [h])
  omega

private theorem rBlok_yol_01_iff {vs : List Nat} :
    BasitYol rBlok 0 1 vs ↔ vs = [0, 1] := by
  constructor
  · intro ⟨hne, hhead, hlast, hnd, hlt, hzk⟩
    match vs with
    | [] => exact (hne rfl).elim
    | [a] =>
      simp at hhead hlast
      omega
    | [a, b] =>
      simp at hhead hlast
      subst hhead
      subst hlast
      rfl
    | a :: b :: c :: rest =>
      have ha : a < 2 := hlt a (by simp)
      have hb : b < 2 := hlt b (by simp)
      have hc : c < 2 := hlt c (by simp)
      have h1 : a ≠ b := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
      have h2 : a ≠ c := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
      have h3 : b ≠ c := fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp [h])
      omega
  · rintro rfl
    exact basitYol_edge ((rBlok_adj_true 0 1).mpr (Or.inl ⟨rfl, rfl⟩))
      (by simp [rBlok, kenarListesinden]) (by simp [rBlok, kenarListesinden]) (by omega)

/-! ### `qBlok` (`K_{2,2}`) facts -/

private def qSide (v : Nat) : Bool := decide (v < 2)

private theorem qBlok_adj_info {u v : Nat} (h : qBlok.adj u v = true) :
    u < 4 ∧ v < 4 ∧ qSide u ≠ qSide v := by
  simp [qBlok, kenarListesinden] at h
  simp [qSide]
  omega

private theorem qBlok_adj_02 : qBlok.adj 0 2 = true := by simp [qBlok, kenarListesinden]
private theorem qBlok_adj_21 : qBlok.adj 2 1 = true := by simp [qBlok, kenarListesinden]
private theorem qBlok_adj_13 : qBlok.adj 1 3 = true := by simp [qBlok, kenarListesinden]
private theorem qBlok_adj_30 : qBlok.adj 3 0 = true := by simp [qBlok, kenarListesinden]
private theorem qBlok_adj_20 : qBlok.adj 2 0 = true := by simp [qBlok, kenarListesinden]
private theorem qBlok_adj_03 : qBlok.adj 0 3 = true := by simp [qBlok, kenarListesinden]

private theorem qBlok_zincir_parity :
    ∀ {vs : List Nat} {a b : Nat}, vs ≠ [] → vs.head? = some a → vs.getLast? = some b →
      ZincirKomsu qBlok vs → (vs.length % 2 = 1 ↔ qSide a = qSide b)
  | [], _, _, hne, _, _, _ => (hne rfl).elim
  | [u], a, b, _, hh, hl, _ => by
    simp at hh hl
    subst hh
    subst hl
    simp
  | u :: v :: rest, a, b, _, hh, hl, ⟨huv, hzk⟩ => by
    simp at hh
    subst hh
    have hflip : qSide u ≠ qSide v := (qBlok_adj_info huv).2.2
    have ih := qBlok_zincir_parity (vs := v :: rest) (a := v) (b := b)
      (by simp) rfl (by simpa using hl) hzk
    have hlen : (u :: v :: rest).length = (v :: rest).length + 1 := rfl
    rw [hlen]
    cases hsu : qSide u <;> cases hsv : qSide v <;> cases hsb : qSide b
    all_goals (simp_all; try omega)

private theorem erase_length_of_mem {xs : List Nat} {a : Nat} (h : a ∈ xs) :
    (xs.erase a).length + 1 = xs.length := by
  induction xs with
  | nil => simp at h
  | cons x rest ih =>
    by_cases hax : x = a
    · subst hax
      simp
    · have hmem : a ∈ rest := by
        rcases List.mem_cons.mp h with rfl | hr
        · exact (hax rfl).elim
        · exact hr
      have hne_beq : (x == a) = false := by
        simpa [beq_eq_false_iff_ne] using hax
      simp [hne_beq]
      have := ih hmem
      omega

private theorem mem_erase_of_ne {xs : List Nat} {a b : Nat} (hb : b ∈ xs) (hne : b ≠ a) :
    b ∈ xs.erase a := by
  induction xs with
  | nil => simp at hb
  | cons x rest ih =>
    by_cases hax : x = a
    · subst hax
      rcases List.mem_cons.mp hb with rfl | hr
      · exact (hne rfl).elim
      · simp [hr]
    · have hne_beq : (x == a) = false := by
        simpa [beq_eq_false_iff_ne] using hax
      rcases List.mem_cons.mp hb with rfl | hr
      · simp [hne_beq]
      · simp [hne_beq, ih hr]

private theorem nodup_subset_len_le :
    ∀ {xs ys : List Nat}, xs.Nodup → (∀ x : Nat, x ∈ xs → x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: rest, ys, hnd, hsub => by
    have ⟨hxnot, hrest⟩ := List.nodup_cons.mp hnd
    have hxys : x ∈ ys := hsub x (by simp)
    have hsub' : ∀ z : Nat, z ∈ rest → z ∈ ys.erase x := by
      intro z hz
      have hzx : z ≠ x := fun h => hxnot (h ▸ hz)
      exact mem_erase_of_ne (hsub z (by simp [hz])) hzx
    have ih := nodup_subset_len_le hrest hsub'
    have he := erase_length_of_mem hxys
    simp only [List.length_cons]
    omega

private theorem nodup_subset_full :
    ∀ {xs ys : List Nat}, xs.Nodup → ys.Nodup → (∀ x : Nat, x ∈ xs → x ∈ ys) →
      xs.length = ys.length → ∀ y : Nat, y ∈ ys → y ∈ xs
  | [], ys, _, _, _, hlen, y, hy => by
    cases ys with
    | nil => simp at hy
    | cons _ _ => simp at hlen
  | x :: rest, ys, hndx, hndy, hsub, hlen, y, hy => by
    by_cases hyx : y = x
    · exact hyx ▸ List.Mem.head _
    · have ⟨hxnot, hrest⟩ := List.nodup_cons.mp hndx
      have hxys : x ∈ ys := hsub x (by simp)
      have hsub' : ∀ z : Nat, z ∈ rest → z ∈ ys.erase x := by
        intro z hz
        exact mem_erase_of_ne (hsub z (by simp [hz])) (fun h => hxnot (h ▸ hz))
      have he := erase_length_of_mem hxys
      have hlen' : rest.length = (ys.erase x).length := by
        simp only [List.length_cons] at hlen
        omega
      have hy' : y ∈ ys.erase x := mem_erase_of_ne hy hyx
      have hmem := nodup_subset_full hrest (hndy.erase x) hsub' hlen' y hy'
      exact List.Mem.tail x hmem

private theorem lt_four_mem_list (u : Nat) (h : u < 4) : u ∈ [0, 1, 2, 3] := by
  simp
  omega

private theorem nodup_lt_four_len_le {vs : List Nat} (hnd : vs.Nodup) (hlt : ∀ u, u ∈ vs → u < 4) :
    vs.length ≤ 4 :=
  nodup_subset_len_le hnd (fun u hu => lt_four_mem_list u (hlt u hu))

private theorem nodup_lt_four_full {vs : List Nat} (hnd : vs.Nodup) (hlt : ∀ u, u ∈ vs → u < 4)
    (hlen : vs.length = 4) (u : Nat) (hu : u < 4) : u ∈ vs :=
  nodup_subset_full hnd (by decide) (fun v hv => lt_four_mem_list v (hlt v hv)) hlen u
    (lt_four_mem_list u hu)

private theorem qBlok_cevrim_iff {c : Nat} :
    (∃ vs : List Nat, BasitCevrim qBlok vs ∧ vs.length = c) ↔ c = 4 := by
  constructor
  · rintro ⟨vs, ⟨u, v, w, rest, rfl, hnd, hlt, hzk, hclose⟩, rfl⟩
    have hle : (u :: v :: w :: rest).length ≤ 4 := nodup_lt_four_len_le hnd hlt
    have hge : 3 ≤ (u :: v :: w :: rest).length := by simp [List.length_cons]
    by_cases h3 : (u :: v :: w :: rest).length = 3
    · have hpar := qBlok_zincir_parity (vs := u :: v :: w :: rest) (a := u)
        (b := (v :: w :: rest).getLast (by simp))
        (by simp) rfl (by simp [List.getLast?_eq_some_getLast]) hzk
      have hsame : qSide u = qSide ((v :: w :: rest).getLast (by simp)) := hpar.mp (by omega)
      have hflip : qSide ((v :: w :: rest).getLast (by simp)) ≠ qSide u :=
        (qBlok_adj_info hclose).2.2
      exact (hflip hsame.symm).elim
    · omega
  · rintro rfl
    refine ⟨[0, 2, 1, 3], ⟨0, 2, 1, [3], rfl, by decide, ?_, ?_, qBlok_adj_30⟩, rfl⟩
    · intro z hz
      simp at hz
      change z < 4
      omega
    · exact ⟨qBlok_adj_02, qBlok_adj_21, qBlok_adj_13, trivial⟩

private theorem qBlok_yol_01_len {vs : List Nat} (h : BasitYol qBlok 0 1 vs) : vs.length = 3 := by
  have hge := basitYol_len_ge_two h (by omega)
  obtain ⟨hne, hh, hl, hnd, hlt, hzk⟩ := h
  have hle := nodup_lt_four_len_le hnd hlt
  have hpar := (qBlok_zincir_parity hne hh hl hzk).mpr (by decide)
  omega

private theorem qBlok_yol_23_len {vs : List Nat} (h : BasitYol qBlok 2 3 vs) : vs.length = 3 := by
  have hge := basitYol_len_ge_two h (by omega)
  obtain ⟨hne, hh, hl, hnd, hlt, hzk⟩ := h
  have hle := nodup_lt_four_len_le hnd hlt
  have hpar := (qBlok_zincir_parity hne hh hl hzk).mpr (by decide)
  omega

private theorem qBlok_disjoint_lens {ps pe : List Nat}
    (h : (BasitYol qBlok 2 0 ps ∧ BasitYol qBlok 1 3 pe) ∨
         (BasitYol qBlok 2 1 ps ∧ BasitYol qBlok 0 3 pe))
    (hdisj : ∀ v : Nat, v ∈ ps → v ∉ pe) :
    ps.length = 2 ∧ pe.length = 2 := by
  rcases h with ⟨hs, he⟩ | ⟨hs, he⟩
  · have hgs := basitYol_len_ge_two hs (by omega)
    have hge := basitYol_len_ge_two he (by omega)
    obtain ⟨hnes, hhs, hls, hnds, hlts, hzks⟩ := hs
    obtain ⟨hnee, hhe, hle', hnde, hlte, hzke⟩ := he
    have hles := nodup_lt_four_len_le hnds hlts
    have hlee := nodup_lt_four_len_le hnde hlte
    have hpars := qBlok_zincir_parity hnes hhs hls hzks
    have hpare := qBlok_zincir_parity hnee hhe hle' hzke
    have hns : qSide 2 ≠ qSide 0 := by decide
    have hne' : qSide 1 ≠ qSide 3 := by decide
    have hps_even : ps.length % 2 = 0 := by
      by_cases hp : ps.length % 2 = 1
      · exact (hns (hpars.mp hp)).elim
      · omega
    have hpe_even : pe.length % 2 = 0 := by
      by_cases hp : pe.length % 2 = 1
      · exact (hne' (hpare.mp hp)).elim
      · omega
    have hps_ne4 : ps.length ≠ 4 := fun h4 =>
      hdisj 1 (nodup_lt_four_full hnds hlts h4 1 (by omega)) (mem_of_head? hhe)
    have hpe_ne4 : pe.length ≠ 4 := fun h4 =>
      hdisj 2 (mem_of_head? hhs) (nodup_lt_four_full hnde hlte h4 2 (by omega))
    omega
  · have hgs := basitYol_len_ge_two hs (by omega)
    have hge := basitYol_len_ge_two he (by omega)
    obtain ⟨hnes, hhs, hls, hnds, hlts, hzks⟩ := hs
    obtain ⟨hnee, hhe, hle', hnde, hlte, hzke⟩ := he
    have hles := nodup_lt_four_len_le hnds hlts
    have hlee := nodup_lt_four_len_le hnde hlte
    have hpars := qBlok_zincir_parity hnes hhs hls hzks
    have hpare := qBlok_zincir_parity hnee hhe hle' hzke
    have hns : qSide 2 ≠ qSide 1 := by decide
    have hne' : qSide 0 ≠ qSide 3 := by decide
    have hps_even : ps.length % 2 = 0 := by
      by_cases hp : ps.length % 2 = 1
      · exact (hns (hpars.mp hp)).elim
      · omega
    have hpe_even : pe.length % 2 = 0 := by
      by_cases hp : pe.length % 2 = 1
      · exact (hne' (hpare.mp hp)).elim
      · omega
    have hps_ne4 : ps.length ≠ 4 := fun h4 =>
      hdisj 0 (nodup_lt_four_full hnds hlts h4 0 (by omega)) (mem_of_head? hhe)
    have hpe_ne4 : pe.length ≠ 4 := fun h4 =>
      hdisj 2 (mem_of_head? hhs) (nodup_lt_four_full hnde hlte h4 2 (by omega))
    omega

/-! ### `KutupIkiBaglantili` preservation for `.sR`, `.sQ`, `.sF` -/

private theorem kutup_ekleR (hDY : DereceYardimci) (kc : KesimCekirdek) {K : SomutKapak}
    (hG : GecerliKapak K) (hKutup : KutupIkiBaglantili K) :
    KutupIkiBaglantili (ekleR K) := by
  obtain ⟨hB, hx, hy, hxy, _, _, _⟩ := hG
  have hBR : Basit (ekleR K).g := hDY.ikiBlokYapistir_basit hB hDY.rBlok_basit
  have hxn : K.g.n < (ekleR K).g.n := by change K.g.n < K.g.n + 2; omega
  have hyn : K.g.n + 1 < (ekleR K).g.n := by change K.g.n + 1 < K.g.n + 2; omega
  have he_nn1 : (ekleR K).g.adj K.g.n (K.g.n + 1) = true := by
    have := (rBlok_adj_true 0 1).mpr (Or.inl ⟨rfl, rfl⟩)
    simp [ekleR, ikiBlokYapistir, rBlok, kenarListesinden]
  have he_x : (ekleR K).g.adj K.x K.g.n = true := by
    simp [ekleR, ikiBlokYapistir, hx, rBlok, kenarListesinden]
  have he_y : (ekleR K).g.adj K.y (K.g.n + 1) = true := by
    simp [ekleR, ikiBlokYapistir, hy, rBlok, kenarListesinden]
  constructor
  · exact ⟨[K.g.n, K.g.n + 1], basitYol_edge he_nn1 hxn hyn (by change K.g.n ≠ K.g.n + 1; omega)⟩
  · intro z u hu huz
    change u < K.g.n + 2 at hu
    by_cases hun : u < K.g.n
    · by_cases hzn : z < K.g.n
      · obtain ⟨t0, ht0, ht0z, p0, hp0, hzp0⟩ := hKutup.2 z u hun huz
        have hp0' := basitYol_lift_left (G2 := rBlok) (x1 := K.x) (y1 := K.y) (x2 := 0) (y2 := 1) hp0
        rcases ht0 with rfl | rfl
        · have he := basitYol_edge he_x (by change K.x < K.g.n + 2; omega) hxn (by omega)
          obtain ⟨p, hp, hzp⟩ := join_paths kc hBR hp0' hzp0 he (not_mem_pair ht0z (by omega))
          exact ⟨K.g.n, Or.inl rfl, by omega, p, hp, hzp⟩
        · have he := basitYol_edge he_y (by change K.y < K.g.n + 2; omega) hyn (by omega)
          obtain ⟨p, hp, hzp⟩ := join_paths kc hBR hp0' hzp0 he (not_mem_pair ht0z (by omega))
          exact ⟨K.g.n + 1, Or.inr rfl, by omega, p, hp, hzp⟩
      · by_cases hzeq : z = K.g.n
        · subst hzeq
          obtain ⟨p0, hp0⟩ := kutup_reach_y hKutup hun
          have hp0' := basitYol_lift_left (G2 := rBlok) (x1 := K.x) (y1 := K.y) (x2 := 0) (y2 := 1) hp0
          have hzp0 : K.g.n ∉ p0 := not_mem_of_lt hp0.2.2.2.2.1 (by omega)
          have he := basitYol_edge he_y (by change K.y < K.g.n + 2; omega) hyn (by omega)
          obtain ⟨p, hp, hzp⟩ := join_paths kc hBR hp0' hzp0 he (not_mem_pair (by omega) (by omega))
          exact ⟨K.g.n + 1, Or.inr rfl, by omega, p, hp, hzp⟩
        · obtain ⟨p0, hp0⟩ := kutup_reach_x kc hB hKutup hun
          have hp0' := basitYol_lift_left (G2 := rBlok) (x1 := K.x) (y1 := K.y) (x2 := 0) (y2 := 1) hp0
          have hzp0 : z ∉ p0 := not_mem_of_lt hp0.2.2.2.2.1 (by omega)
          have he := basitYol_edge he_x (by change K.x < K.g.n + 2; omega) hxn (by omega)
          obtain ⟨p, hp, hzp⟩ := join_paths kc hBR hp0' hzp0 he (not_mem_pair (by omega) (by omega))
          exact ⟨K.g.n, Or.inl rfl, by omega, p, hp, hzp⟩
    · have : u = K.g.n ∨ u = K.g.n + 1 := by omega
      rcases this with rfl | rfl
      · exact ⟨K.g.n, Or.inl rfl, huz, [K.g.n], basitYol_singleton hxn, by simp [huz.symm]⟩
      · exact ⟨K.g.n + 1, Or.inr rfl, huz, [K.g.n + 1], basitYol_singleton hyn, by simp [huz.symm]⟩

private theorem kutup_ekleQ (hDY : DereceYardimci) (kc : KesimCekirdek) {K : SomutKapak}
    (hG : GecerliKapak K) (hKutup : KutupIkiBaglantili K) :
    KutupIkiBaglantili (ekleQ K) := by
  obtain ⟨hB, hx, hy, hxy, _, _, _⟩ := hG
  have hBQ : Basit (ekleQ K).g := hDY.ikiBlokYapistir_basit hB hDY.qBlok_basit
  have h0n : K.g.n < (ekleQ K).g.n := by change K.g.n < K.g.n + 4; omega
  have h1n : K.g.n + 1 < (ekleQ K).g.n := by change K.g.n + 1 < K.g.n + 4; omega
  have h2n : K.g.n + 2 < (ekleQ K).g.n := by change K.g.n + 2 < K.g.n + 4; omega
  have h3n : K.g.n + 3 < (ekleQ K).g.n := by change K.g.n + 3 < K.g.n + 4; omega
  have he_x0 : (ekleQ K).g.adj K.x K.g.n = true := by
    simp [ekleQ, ikiBlokYapistir, hx, qBlok, kenarListesinden]
  have he_y1 : (ekleQ K).g.adj K.y (K.g.n + 1) = true := by
    simp [ekleQ, ikiBlokYapistir, hy, qBlok, kenarListesinden]
  have he_02 : (ekleQ K).g.adj K.g.n (K.g.n + 2) = true := by
    simp [ekleQ, ikiBlokYapistir, qBlok, kenarListesinden]
  have he_03 : (ekleQ K).g.adj K.g.n (K.g.n + 3) = true := by
    simp [ekleQ, ikiBlokYapistir, qBlok, kenarListesinden]
  have he_12 : (ekleQ K).g.adj (K.g.n + 1) (K.g.n + 2) = true := by
    simp [ekleQ, ikiBlokYapistir, qBlok, kenarListesinden]; omega
  have he_13 : (ekleQ K).g.adj (K.g.n + 1) (K.g.n + 3) = true := by
    simp [ekleQ, ikiBlokYapistir, qBlok, kenarListesinden]; omega
  have he_20 : (ekleQ K).g.adj (K.g.n + 2) K.g.n = true := by
    simp [ekleQ, ikiBlokYapistir, qBlok, kenarListesinden]
  constructor
  · have p1 := basitYol_edge he_20 h2n h0n (by omega)
    have p2 := basitYol_edge he_03 h0n h3n (by omega)
    obtain ⟨p, hp, _⟩ := join_paths kc hBQ p1 (not_mem_pair (z := (ekleQ K).g.n) (by omega) (by omega))
      p2 (not_mem_pair (z := (ekleQ K).g.n) (by omega) (by omega))
    exact ⟨p, hp⟩
  · intro z u hu huz
    change u < K.g.n + 4 at hu
    by_cases hun : u < K.g.n
    · by_cases hzn : z < K.g.n
      · obtain ⟨t0, ht0, ht0z, p0, hp0, hzp0⟩ := hKutup.2 z u hun huz
        have hp0' := basitYol_lift_left (G2 := qBlok) (x1 := K.x) (y1 := K.y) (x2 := 0) (y2 := 1) hp0
        rcases ht0 with rfl | rfl
        · have e1 := basitYol_edge he_x0 (by change K.x < K.g.n + 4; omega) h0n (by omega)
          have e2 := basitYol_edge he_02 h0n h2n (by omega)
          obtain ⟨q1, hq1, hzq1⟩ := join_paths kc hBQ hp0' hzp0 e1 (not_mem_pair ht0z (by omega))
          obtain ⟨p, hp, hzp⟩ := join_paths kc hBQ hq1 hzq1 e2 (not_mem_pair (by omega) (by omega))
          exact ⟨K.g.n + 2, Or.inl rfl, by omega, p, hp, hzp⟩
        · have e1 := basitYol_edge he_y1 (by change K.y < K.g.n + 4; omega) h1n (by omega)
          have e2 := basitYol_edge he_12 h1n h2n (by omega)
          obtain ⟨q1, hq1, hzq1⟩ := join_paths kc hBQ hp0' hzp0 e1 (not_mem_pair ht0z (by omega))
          obtain ⟨p, hp, hzp⟩ := join_paths kc hBQ hq1 hzq1 e2 (not_mem_pair (by omega) (by omega))
          exact ⟨K.g.n + 2, Or.inl rfl, by omega, p, hp, hzp⟩
      · by_cases hz0 : z = K.g.n
        · subst hz0
          obtain ⟨p0, hp0⟩ := kutup_reach_y hKutup hun
          have hp0' := basitYol_lift_left (G2 := qBlok) (x1 := K.x) (y1 := K.y) (x2 := 0) (y2 := 1) hp0
          have hzp0 : K.g.n ∉ p0 := not_mem_of_lt hp0.2.2.2.2.1 (by omega)
          have e1 := basitYol_edge he_y1 (by change K.y < K.g.n + 4; omega) h1n (by omega)
          have e2 := basitYol_edge he_12 h1n h2n (by omega)
          obtain ⟨q1, hq1, hzq1⟩ := join_paths kc hBQ hp0' hzp0 e1 (not_mem_pair (by omega) (by omega))
          obtain ⟨p, hp, hzp⟩ := join_paths kc hBQ hq1 hzq1 e2 (not_mem_pair (by omega) (by omega))
          exact ⟨K.g.n + 2, Or.inl rfl, by omega, p, hp, hzp⟩
        · obtain ⟨p0, hp0⟩ := kutup_reach_x kc hB hKutup hun
          have hp0' := basitYol_lift_left (G2 := qBlok) (x1 := K.x) (y1 := K.y) (x2 := 0) (y2 := 1) hp0
          have hzp0 : z ∉ p0 := not_mem_of_lt hp0.2.2.2.2.1 (by omega)
          have e1 := basitYol_edge he_x0 (by change K.x < K.g.n + 4; omega) h0n (by omega)
          obtain ⟨q1, hq1, hzq1⟩ := join_paths kc hBQ hp0' hzp0 e1 (not_mem_pair (by omega) (by omega))
          by_cases hz2 : z = K.g.n + 2
          · subst hz2
            have e2 := basitYol_edge he_03 h0n h3n (by omega)
            obtain ⟨p, hp, hzp⟩ := join_paths kc hBQ hq1 hzq1 e2 (not_mem_pair (by omega) (by omega))
            exact ⟨K.g.n + 3, Or.inr rfl, by omega, p, hp, hzp⟩
          · have e2 := basitYol_edge he_02 h0n h2n (by omega)
            obtain ⟨p, hp, hzp⟩ := join_paths kc hBQ hq1 hzq1 e2 (not_mem_pair (by omega) (by omega))
            exact ⟨K.g.n + 2, Or.inl rfl, by omega, p, hp, hzp⟩
    · have : u = K.g.n ∨ u = K.g.n + 1 ∨ u = K.g.n + 2 ∨ u = K.g.n + 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · by_cases hz2 : z = K.g.n + 2
        · exact ⟨K.g.n + 3, Or.inr rfl, by omega, [K.g.n, K.g.n + 3],
            basitYol_edge he_03 h0n h3n (by omega), not_mem_pair (by omega) (by omega)⟩
        · exact ⟨K.g.n + 2, Or.inl rfl, by omega, [K.g.n, K.g.n + 2],
            basitYol_edge he_02 h0n h2n (by omega), not_mem_pair (by omega) (by omega)⟩
      · by_cases hz2 : z = K.g.n + 2
        · exact ⟨K.g.n + 3, Or.inr rfl, by omega, [K.g.n + 1, K.g.n + 3],
            basitYol_edge he_13 h1n h3n (by omega), not_mem_pair (by omega) (by omega)⟩
        · exact ⟨K.g.n + 2, Or.inl rfl, by omega, [K.g.n + 1, K.g.n + 2],
            basitYol_edge he_12 h1n h2n (by omega), not_mem_pair (by omega) (by omega)⟩
      · exact ⟨K.g.n + 2, Or.inl rfl, huz, [K.g.n + 2], basitYol_singleton h2n, by simp [huz.symm]⟩
      · exact ⟨K.g.n + 3, Or.inr rfl, huz, [K.g.n + 3], basitYol_singleton h3n, by simp [huz.symm]⟩

private theorem kutup_ekleF (hDY : DereceYardimci) (kc : KesimCekirdek)
    {K Kf : SomutKapak} (hG : GecerliKapak K) (hKutup : KutupIkiBaglantili K)
    (hGF : GecerliKapak Kf) (hKutupF : KutupIkiBaglantili Kf) :
    KutupIkiBaglantili (ekleF K Kf) := by
  have hB : Basit K.g := hG.1
  have hx : K.x < K.g.n := hG.2.1
  have hy : K.y < K.g.n := hG.2.2.1
  have hBF : Basit Kf.g := hGF.1
  have hxF : Kf.x < Kf.g.n := hGF.2.1
  have hyF : Kf.y < Kf.g.n := hGF.2.2.1
  have hBfull : Basit (ekleF K Kf).g := hDY.ikiBlokYapistir_basit hB (hDY.fBlok_basit hGF)
  have hn_lt : K.g.n < (ekleF K Kf).g.n := by change K.g.n < K.g.n + (2 + Kf.g.n); omega
  have hn1_lt : K.g.n + 1 < (ekleF K Kf).g.n := by change K.g.n + 1 < K.g.n + (2 + Kf.g.n); omega
  have hFx_lt : K.g.n + (2 + Kf.x) < (ekleF K Kf).g.n := by
    change K.g.n + (2 + Kf.x) < K.g.n + (2 + Kf.g.n); omega
  have hFy_lt : K.g.n + (2 + Kf.y) < (ekleF K Kf).g.n := by
    change K.g.n + (2 + Kf.y) < K.g.n + (2 + Kf.g.n); omega
  have he_x : (ekleF K Kf).g.adj K.x K.g.n = true := by
    simp [ekleF, fBlok, bosIkiBlok, ikiBlokYapistir, hx]
    omega
  have he_y : (ekleF K Kf).g.adj K.y (K.g.n + 1) = true := by
    simp [ekleF, fBlok, bosIkiBlok, ikiBlokYapistir, hy]
    split <;> omega
  have he_nFx : (ekleF K Kf).g.adj K.g.n (K.g.n + (2 + Kf.x)) = true := by
    have hsub1 : ¬ (K.g.n < K.g.n) := by omega
    have hsub2 : K.g.n < K.g.n + (2 + Kf.g.n) := by omega
    have hsub3 : ¬ (K.g.n + (2 + Kf.x) < K.g.n) := by omega
    have hsub4 : K.g.n + (2 + Kf.x) < K.g.n + (2 + Kf.g.n) := by omega
    have hsub5 : ¬ (2 + Kf.x < 2) := by omega
    have hsub6 : 2 + Kf.x < 2 + Kf.g.n := by omega
    simp [ekleF, fBlok, bosIkiBlok, ikiBlokYapistir, hsub1, hsub2, hsub3, hsub4, hsub5, hsub6]
  have he_Fyn1 : (ekleF K Kf).g.adj (K.g.n + (2 + Kf.y)) (K.g.n + 1) = true := by
    have hsub1 : ¬ (K.g.n + (2 + Kf.y) < K.g.n) := by omega
    have hsub2 : K.g.n + (2 + Kf.y) < K.g.n + (2 + Kf.g.n) := by omega
    have hsub3 : ¬ (K.g.n + 1 < K.g.n) := by omega
    have hsub4 : K.g.n + 1 < K.g.n + (2 + Kf.g.n) := by omega
    have hsub5 : ¬ (2 + Kf.y < 2) := by omega
    have hsub6 : 2 + Kf.y < 2 + Kf.g.n := by omega
    simp [ekleF, fBlok, bosIkiBlok, ikiBlokYapistir, hsub1, hsub2, hsub3, hsub4, hsub5, hsub6]
  have he_Fxn : (ekleF K Kf).g.adj (K.g.n + (2 + Kf.x)) K.g.n = true := by
    rw [hBfull.2.1]; exact he_nFx
  have liftF : ∀ {a b : Nat} {p : List Nat}, BasitYol Kf.g a b p →
      BasitYol (ekleF K Kf).g (K.g.n + (2 + a)) (K.g.n + (2 + b))
        ((p.map (2 + ·)).map (K.g.n + ·)) := by
    intro a b p hp
    have hp1 := basitYol_lift_right (G1 := bosIkiBlok) (x1 := 0) (y1 := 1) (x2 := Kf.x) (y2 := Kf.y) hp
    exact basitYol_lift_right (G1 := K.g) (x1 := K.x) (y1 := K.y) (x2 := 0) (y2 := 1) hp1
  constructor
  · obtain ⟨pF, hpF⟩ := hKutupF.1
    have hpF' := liftF hpF
    have e1 := basitYol_edge he_nFx hn_lt hFx_lt (by omega)
    have e2 := basitYol_edge he_Fyn1 hFy_lt hn1_lt (by omega)
    let zd := (ekleF K Kf).g.n
    have hzF : zd ∉ (pF.map (2 + ·)).map (K.g.n + ·) := not_mem_of_lt hpF'.2.2.2.2.1 (by omega)
    obtain ⟨q1, hq1, hzq1⟩ := join_paths kc hBfull e1 (not_mem_pair (by omega) (by omega)) hpF' hzF
    obtain ⟨p, hp, _⟩ := join_paths kc hBfull hq1 hzq1 e2 (not_mem_pair (by omega) (by omega))
    exact ⟨p, hp⟩
  · intro z u hu huz
    change u < K.g.n + (2 + Kf.g.n) at hu
    by_cases hun : u < K.g.n
    · by_cases hzn : z < K.g.n
      · obtain ⟨t0, ht0, ht0z, p0, hp0, hzp0⟩ := hKutup.2 z u hun huz
        have hp0' := basitYol_lift_left (G2 := fBlok Kf) (x1 := K.x) (y1 := K.y) (x2 := 0) (y2 := 1) hp0
        rcases ht0 with rfl | rfl
        · have e := basitYol_edge he_x (by change K.x < K.g.n + (2 + Kf.g.n); omega) hn_lt (by omega)
          obtain ⟨p, hp, hzp⟩ := join_paths kc hBfull hp0' hzp0 e (not_mem_pair ht0z (by omega))
          exact ⟨K.g.n, Or.inl rfl, by omega, p, hp, hzp⟩
        · have e := basitYol_edge he_y (by change K.y < K.g.n + (2 + Kf.g.n); omega) hn1_lt (by omega)
          obtain ⟨p, hp, hzp⟩ := join_paths kc hBfull hp0' hzp0 e (not_mem_pair ht0z (by omega))
          exact ⟨K.g.n + 1, Or.inr rfl, by omega, p, hp, hzp⟩
      · by_cases hzeq : z = K.g.n
        · subst hzeq
          obtain ⟨p0, hp0⟩ := kutup_reach_y hKutup hun
          have hp0' := basitYol_lift_left (G2 := fBlok Kf) (x1 := K.x) (y1 := K.y) (x2 := 0) (y2 := 1) hp0
          have hzp0 : K.g.n ∉ p0 := not_mem_of_lt hp0.2.2.2.2.1 (by omega)
          have e := basitYol_edge he_y (by change K.y < K.g.n + (2 + Kf.g.n); omega) hn1_lt (by omega)
          obtain ⟨p, hp, hzp⟩ := join_paths kc hBfull hp0' hzp0 e (not_mem_pair (by omega) (by omega))
          exact ⟨K.g.n + 1, Or.inr rfl, by omega, p, hp, hzp⟩
        · obtain ⟨p0, hp0⟩ := kutup_reach_x kc hB hKutup hun
          have hp0' := basitYol_lift_left (G2 := fBlok Kf) (x1 := K.x) (y1 := K.y) (x2 := 0) (y2 := 1) hp0
          have hzp0 : z ∉ p0 := not_mem_of_lt hp0.2.2.2.2.1 (by omega)
          have e := basitYol_edge he_x (by change K.x < K.g.n + (2 + Kf.g.n); omega) hn_lt (by omega)
          obtain ⟨p, hp, hzp⟩ := join_paths kc hBfull hp0' hzp0 e (not_mem_pair (by omega) (by omega))
          exact ⟨K.g.n, Or.inl rfl, by omega, p, hp, hzp⟩
    · by_cases hun2 : u < K.g.n + 2
      · have : u = K.g.n ∨ u = K.g.n + 1 := by omega
        rcases this with rfl | rfl
        · exact ⟨K.g.n, Or.inl rfl, huz, [K.g.n], basitYol_singleton hn_lt, by simp [huz.symm]⟩
        · exact ⟨K.g.n + 1, Or.inr rfl, huz, [K.g.n + 1], basitYol_singleton hn1_lt, by simp [huz.symm]⟩
      · let u' := u - (K.g.n + 2)
        have hu' : u' < Kf.g.n := by omega
        have hu_eq : K.g.n + (2 + u') = u := by omega
        by_cases hzn2 : z < K.g.n + 2
        · by_cases hzeq : z = K.g.n
          · subst hzeq
            obtain ⟨p0, hp0⟩ := kutup_reach_y hKutupF hu'
            have hp0' := liftF hp0
            rw [hu_eq] at hp0'
            have hzp0 : K.g.n ∉ (p0.map (2 + ·)).map (K.g.n + ·) := by
              intro hmem
              rcases List.mem_map.mp hmem with ⟨w, hw, heq⟩
              rcases List.mem_map.mp hw with ⟨v, _, rfl⟩
              omega
            have e := basitYol_edge he_Fyn1 hFy_lt hn1_lt (by omega)
            obtain ⟨p, hp, hzp⟩ := join_paths kc hBfull hp0' hzp0 e (not_mem_pair (by omega) (by omega))
            exact ⟨K.g.n + 1, Or.inr rfl, by omega, p, hp, hzp⟩
          · obtain ⟨p0, hp0⟩ := kutup_reach_x kc hBF hKutupF hu'
            have hp0' := liftF hp0
            rw [hu_eq] at hp0'
            have hzp0 : z ∉ (p0.map (2 + ·)).map (K.g.n + ·) := by
              intro hmem
              rcases List.mem_map.mp hmem with ⟨w, hw, heq⟩
              rcases List.mem_map.mp hw with ⟨v, _, rfl⟩
              omega
            have e := basitYol_edge he_Fxn hFx_lt hn_lt (by omega)
            obtain ⟨p, hp, hzp⟩ := join_paths kc hBfull hp0' hzp0 e (not_mem_pair (by omega) (by omega))
            exact ⟨K.g.n, Or.inl rfl, by omega, p, hp, hzp⟩
        · let z' := z - (K.g.n + 2)
          have hu'z' : u' ≠ z' := by omega
          obtain ⟨t0, ht0, ht0z, p0, hp0, hzp0⟩ := hKutupF.2 z' u' hu' hu'z'
          have hp0' := liftF hp0
          rw [hu_eq] at hp0'
          have hzp0' : z ∉ (p0.map (2 + ·)).map (K.g.n + ·) := by
            intro hmem
            rcases List.mem_map.mp hmem with ⟨w, hw, heq⟩
            rcases List.mem_map.mp hw with ⟨v, hv, rfl⟩
            have : v = z' := by omega
            exact hzp0 (this ▸ hv)
          rcases ht0 with rfl | rfl
          · have e := basitYol_edge he_Fxn hFx_lt hn_lt (by omega)
            obtain ⟨p, hp, hzp⟩ := join_paths kc hBfull hp0' hzp0' e (not_mem_pair (by omega) (by omega))
            exact ⟨K.g.n, Or.inl rfl, by omega, p, hp, hzp⟩
          · have e := basitYol_edge he_Fyn1 hFy_lt hn1_lt (by omega)
            obtain ⟨p, hp, hzp⟩ := join_paths kc hBfull hp0' hzp0' e (not_mem_pair (by omega) (by omega))
            exact ⟨K.g.n + 1, Or.inr rfl, by omega, p, hp, hzp⟩

/-! ### Main theorem `la05b2` -/

theorem la05b2 : Hedef_LA05b2 := by
  intro hDY kc K S A hK hA
  have hG : GecerliKapak K := hK.1
  obtain ⟨_, hIki, hP, hC⟩ := hK
  have hB : Basit K.g := hG.1
  have hx : K.x < K.g.n := hG.2.1
  have hy : K.y < K.g.n := hG.2.2.1
  have hxy : K.x ≠ K.y := hG.2.2.2.1
  have hKutup : KutupIkiBaglantili K :=
    (kc.kutupIkiBaglantili_iff K hB hx hy hxy).mp hIki
  match A with
  | .sR =>
    have hG' : GecerliKapak (ekleR K) := hDY.ekleAtom_gecerli (A := .sR) hG trivial
    have hKutup' : KutupIkiBaglantili (ekleR K) := kutup_ekleR hDY kc hG hKutup
    have hIki' : IkiBaglantili (kutupKapat (ekleR K)) :=
      (kc.kutupIkiBaglantili_iff (ekleR K) hG'.1 hG'.2.1 hG'.2.2.1 hG'.2.2.2.1).mpr hKutup'
    have hKK : KesimKosul K.g rBlok K.x K.y 0 1 :=
      ⟨hB, hDY.rBlok_basit, hx, hy, hxy, by simp [rBlok, kenarListesinden], by simp [rBlok, kenarListesinden], by omega⟩
    refine ⟨hG', hIki', ?_, ?_⟩
    · intro p
      change (∃ vs : List Nat, BasitYol (ikiBlokYapistir K.g rBlok K.x K.y 0 1) (K.g.n + 0) (K.g.n + 1) vs ∧ vs.length = p + 1) ↔
        p ∈ [1] ++ S.P.map (· + 2)
      rw [show (∃ vs : List Nat, BasitYol (ikiBlokYapistir K.g rBlok K.x K.y 0 1) (K.g.n + 0) (K.g.n + 1) vs ∧ vs.length = p + 1) ↔
          (∃ vs2 : List Nat, BasitYol rBlok 0 1 vs2 ∧ vs2.length = p + 1) ∨
          (∃ (p1 ps pe : List Nat), BasitYol K.g K.x K.y p1 ∧
            ((BasitYol rBlok 0 0 ps ∧ BasitYol rBlok 1 1 pe) ∨
             (BasitYol rBlok 0 1 ps ∧ BasitYol rBlok 0 1 pe)) ∧
            (∀ v : Nat, v ∈ ps → v ∉ pe) ∧ p + 1 = ps.length + p1.length + pe.length)
        from kc.ikiBlokYapistir_sagYol_iff K.g rBlok K.x K.y 0 1 0 1 (p + 1) hKK
          (by simp [rBlok, kenarListesinden]) (by simp [rBlok, kenarListesinden]) (by omega)]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map]
      constructor
      · rintro (⟨vs2, hvs2, hlen⟩ | ⟨p1, ps, pe, hp1, hpair, hdisj, hlen⟩)
        · have := rBlok_yol_01_iff.mp hvs2
          subst this
          exact Or.inl (by simp at hlen; omega)
        · rcases hpair with ⟨h00, h11⟩ | ⟨h01, h01'⟩
          · have hs := (basitYol_self_iff.mp h00).2
            have he := (basitYol_self_iff.mp h11).2
            subst hs; subst he
            have hplen := basitYol_len_ge_two hp1 hxy
            refine Or.inr ⟨p1.length - 1, ?_, by simp at hlen; omega⟩
            exact (hP (p1.length - 1)).mp ⟨p1, hp1, by omega⟩
          · have hs := rBlok_yol_01_iff.mp h01
            have he := rBlok_yol_01_iff.mp h01'
            subst hs; subst he
            exact (hdisj 0 (by simp) (by simp)).elim
      · rintro (rfl | ⟨q, hq, rfl⟩)
        · exact Or.inl ⟨[0, 1], rBlok_yol_01_iff.mpr rfl, rfl⟩
        · obtain ⟨p1, hp1, hlen1⟩ := (hP q).mpr hq
          refine Or.inr ⟨p1, [0], [1], hp1,
            Or.inl ⟨basitYol_self_iff.mpr ⟨by simp [rBlok, kenarListesinden], rfl⟩,
                    basitYol_self_iff.mpr ⟨by simp [rBlok, kenarListesinden], rfl⟩⟩,
            by intro v hv; simp at hv; subst hv; simp, by simp; omega⟩
    · intro c
      change (∃ vs : List Nat, BasitCevrim (ikiBlokYapistir K.g rBlok K.x K.y 0 1) vs ∧ vs.length = c) ↔
        c ∈ S.C ++ [] ++ ikiliToplam S.P [1] 2
      rw [kc.ikiBlokYapistir_cevrim_iff K.g rBlok K.x K.y 0 1 c hKK, hC c]
      simp only [List.append_nil, List.mem_append, mem_ikiliToplam, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (h1 | ⟨vs2, hvs2, _⟩ | ⟨p1, p2, hp1, hp2, hl⟩)
        · exact Or.inl h1
        · exact (rBlok_no_cevrim hvs2).elim
        · have := rBlok_yol_01_iff.mp hp2
          subst this
          have hplen := basitYol_len_ge_two hp1 hxy
          refine Or.inr ⟨p1.length - 1, 1, ?_, rfl, by simp at hl; omega⟩
          exact (hP (p1.length - 1)).mp ⟨p1, hp1, by omega⟩
      · rintro (h1 | ⟨q, _, hq, rfl, rfl⟩)
        · exact Or.inl h1
        · obtain ⟨p1, hp1, hlen1⟩ := (hP q).mpr hq
          exact Or.inr (Or.inr ⟨p1, [0, 1], hp1, rBlok_yol_01_iff.mpr rfl, by simp; omega⟩)
  | .sQ =>
    have hG' : GecerliKapak (ekleQ K) := hDY.ekleAtom_gecerli (A := .sQ) hG trivial
    have hKutup' : KutupIkiBaglantili (ekleQ K) := kutup_ekleQ hDY kc hG hKutup
    have hIki' : IkiBaglantili (kutupKapat (ekleQ K)) :=
      (kc.kutupIkiBaglantili_iff (ekleQ K) hG'.1 hG'.2.1 hG'.2.2.1 hG'.2.2.2.1).mpr hKutup'
    have hKK : KesimKosul K.g qBlok K.x K.y 0 1 :=
      ⟨hB, hDY.qBlok_basit, hx, hy, hxy, by simp [qBlok, kenarListesinden], by simp [qBlok, kenarListesinden], by omega⟩
    refine ⟨hG', hIki', ?_, ?_⟩
    · intro p
      change (∃ vs : List Nat, BasitYol (ikiBlokYapistir K.g qBlok K.x K.y 0 1) (K.g.n + 2) (K.g.n + 3) vs ∧ vs.length = p + 1) ↔
        p ∈ [2] ++ S.P.map (· + 4)
      rw [kc.ikiBlokYapistir_sagYol_iff K.g qBlok K.x K.y 0 1 2 3 (p + 1) hKK
        (by simp [qBlok, kenarListesinden]) (by simp [qBlok, kenarListesinden]) (by omega)]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map]
      constructor
      · rintro (⟨vs2, hvs2, hlen⟩ | ⟨p1, ps, pe, hp1, hpair, hdisj, hlen⟩)
        · have := qBlok_yol_23_len hvs2
          exact Or.inl (by omega)
        · have ⟨hps, hpe⟩ := qBlok_disjoint_lens hpair hdisj
          have hplen := basitYol_len_ge_two hp1 hxy
          refine Or.inr ⟨p1.length - 1, ?_, by omega⟩
          exact (hP (p1.length - 1)).mp ⟨p1, hp1, by omega⟩
      · rintro (rfl | ⟨q, hq, rfl⟩)
        · refine Or.inl ⟨[2, 0, 3], ⟨by simp, rfl, rfl, by decide, ?_, ?_⟩, rfl⟩
          · intro w hw; simp at hw; simp [qBlok, kenarListesinden]; omega
          · exact ⟨qBlok_adj_20, qBlok_adj_03, trivial⟩
        · obtain ⟨p1, hp1, hlen1⟩ := (hP q).mpr hq
          refine Or.inr ⟨p1, [2, 0], [1, 3], hp1,
            Or.inl ⟨basitYol_edge qBlok_adj_20 (by simp [qBlok, kenarListesinden]) (by simp [qBlok, kenarListesinden]) (by omega),
                    basitYol_edge qBlok_adj_13 (by simp [qBlok, kenarListesinden]) (by simp [qBlok, kenarListesinden]) (by omega)⟩,
            by intro v hv; simp at hv; rcases hv with rfl | rfl <;> simp, by simp; omega⟩
    · intro c
      change (∃ vs : List Nat, BasitCevrim (ikiBlokYapistir K.g qBlok K.x K.y 0 1) vs ∧ vs.length = c) ↔
        c ∈ S.C ++ [4] ++ ikiliToplam S.P [2] 2
      rw [kc.ikiBlokYapistir_cevrim_iff K.g qBlok K.x K.y 0 1 c hKK, hC c]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_ikiliToplam]
      rw [qBlok_cevrim_iff]
      constructor
      · rintro (h1 | rfl | ⟨p1, p2, hp1, hp2, hl⟩)
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr rfl)
        · have h2len := qBlok_yol_01_len hp2
          have hplen := basitYol_len_ge_two hp1 hxy
          refine Or.inr ⟨p1.length - 1, 2, ?_, rfl, by omega⟩
          exact (hP (p1.length - 1)).mp ⟨p1, hp1, by omega⟩
      · rintro ((h1 | rfl) | ⟨q, _, hq, rfl, rfl⟩)
        · exact Or.inl h1
        · exact Or.inr (Or.inl rfl)
        · obtain ⟨p1, hp1, hlen1⟩ := (hP q).mpr hq
          refine Or.inr (Or.inr ⟨p1, [0, 2, 1], hp1, ⟨by simp, rfl, rfl, by decide, ?_, ?_⟩, by simp; omega⟩)
          · intro w hw; simp at hw; simp [qBlok, kenarListesinden]; omega
          · exact ⟨qBlok_adj_02, qBlok_adj_21, trivial⟩
  | .sF Kf Sf =>
    have hGF : GecerliKapak Kf := hA.1
    obtain ⟨_, hIkiF, hPF, hCF⟩ := hA
    have hBF : Basit Kf.g := hGF.1
    have hxF : Kf.x < Kf.g.n := hGF.2.1
    have hyF : Kf.y < Kf.g.n := hGF.2.2.1
    have hxyF : Kf.x ≠ Kf.y := hGF.2.2.2.1
    have hKutupF : KutupIkiBaglantili Kf :=
      (kc.kutupIkiBaglantili_iff Kf hBF hxF hyF hxyF).mp hIkiF
    have hG' : GecerliKapak (ekleF K Kf) := hDY.ekleAtom_gecerli (A := .sF Kf Sf) hG hGF
    have hKutup' : KutupIkiBaglantili (ekleF K Kf) := kutup_ekleF hDY kc hG hKutup hGF hKutupF
    have hIki' : IkiBaglantili (kutupKapat (ekleF K Kf)) :=
      (kc.kutupIkiBaglantili_iff (ekleF K Kf) hG'.1 hG'.2.1 hG'.2.2.1 hG'.2.2.2.1).mpr hKutup'
    have hBbos : Basit bosIkiBlok := hDY.bosIkiBlok_basit
    have hKKf : KesimKosul bosIkiBlok Kf.g 0 1 Kf.x Kf.y :=
      ⟨hBbos, hBF, by simp [bosIkiBlok], by simp [bosIkiBlok], by omega, hxF, hyF, hxyF⟩
    have hBfB : Basit (fBlok Kf) := hDY.fBlok_basit hGF
    have hKK : KesimKosul K.g (fBlok Kf) K.x K.y 0 1 :=
      ⟨hB, hBfB, hx, hy, hxy, by change 0 < 2 + Kf.g.n; omega, by change 1 < 2 + Kf.g.n; omega, by omega⟩
    have fBlok_C : ∀ c : Nat, (∃ vs : List Nat, BasitCevrim (fBlok Kf) vs ∧ vs.length = c) ↔ c ∈ Sf.C := by
      intro c
      change (∃ vs : List Nat, BasitCevrim (ikiBlokYapistir bosIkiBlok Kf.g 0 1 Kf.x Kf.y) vs ∧ vs.length = c) ↔ c ∈ Sf.C
      rw [kc.ikiBlokYapistir_cevrim_iff bosIkiBlok Kf.g 0 1 Kf.x Kf.y c hKKf, hCF c]
      constructor
      · rintro (⟨vs1, hvs1, _⟩ | h2 | ⟨p1, _, hp1, _, _⟩)
        · exact (bos_no_cevrim hvs1).elim
        · exact h2
        · exact (bos_no_yol_01 hp1).elim
      · intro h2
        exact Or.inr (Or.inl h2)
    have fBlok_P : ∀ m : Nat, (∃ vs : List Nat, BasitYol (fBlok Kf) 0 1 vs ∧ vs.length = m) ↔
        ∃ k : Nat, k ∈ Sf.P.map (· + 2) ∧ m = k + 1 := by
      intro m
      change (∃ vs : List Nat, BasitYol (ikiBlokYapistir bosIkiBlok Kf.g 0 1 Kf.x Kf.y) 0 1 vs ∧ vs.length = m) ↔ _
      rw [kc.ikiBlokYapistir_solYol_iff bosIkiBlok Kf.g 0 1 Kf.x Kf.y 0 1 m hKKf
        (by simp [bosIkiBlok]) (by simp [bosIkiBlok]) (by omega)]
      simp only [List.mem_map]
      constructor
      · rintro (⟨vs1, hvs1, _⟩ | ⟨p2, ps, pe, hp2, hpair, _, hlen⟩)
        · exact (bos_no_yol_01 hvs1).elim
        · rcases hpair with ⟨h00, h11⟩ | ⟨h01, _⟩
          · have hs := (basitYol_self_iff.mp h00).2
            have he := (basitYol_self_iff.mp h11).2
            subst hs; subst he
            have hplen := basitYol_len_ge_two hp2 hxyF
            refine ⟨p2.length + 1, ⟨p2.length - 1, ?_, by omega⟩, by simp at hlen; omega⟩
            exact (hPF (p2.length - 1)).mp ⟨p2, hp2, by omega⟩
          · exact (bos_no_yol_01 h01).elim
      · rintro ⟨_, ⟨pf, hpf, rfl⟩, rfl⟩
        obtain ⟨p2, hp2, hlen2⟩ := (hPF pf).mpr hpf
        refine Or.inr ⟨p2, [0], [1], hp2,
          Or.inl ⟨basitYol_self_iff.mpr ⟨by simp [bosIkiBlok], rfl⟩,
                  basitYol_self_iff.mpr ⟨by simp [bosIkiBlok], rfl⟩⟩,
          by intro v hv; simp at hv; subst hv; simp, by simp; omega⟩
    have fBlok_self : ∀ a : Nat, a < 2 → ∀ vs : List Nat,
        BasitYol (fBlok Kf) a a vs ↔ vs = [a] := by
      intro a ha vs
      rw [basitYol_self_iff]
      have : a < (fBlok Kf).n := by change a < 2 + Kf.g.n; omega
      simp [this]
    refine ⟨hG', hIki', ?_, ?_⟩
    · intro p
      change (∃ vs : List Nat, BasitYol (ikiBlokYapistir K.g (fBlok Kf) K.x K.y 0 1) (K.g.n + 0) (K.g.n + 1) vs ∧ vs.length = p + 1) ↔
        p ∈ Sf.P.map (· + 2) ++ S.P.map (· + 2)
      rw [kc.ikiBlokYapistir_sagYol_iff K.g (fBlok Kf) K.x K.y 0 1 0 1 (p + 1) hKK
        (by change 0 < 2 + Kf.g.n; omega) (by change 1 < 2 + Kf.g.n; omega) (by omega)]
      simp only [List.mem_append, List.mem_map]
      constructor
      · rintro (h2 | ⟨p1, ps, pe, hp1, hpair, hdisj, hlen⟩)
        · obtain ⟨k, hk, heq⟩ := (fBlok_P (p + 1)).mp h2
          rcases List.mem_map.mp hk with ⟨pf, hpf, rfl⟩
          exact Or.inl ⟨pf, hpf, by omega⟩
        · rcases hpair with ⟨h00, h11⟩ | ⟨h01, h01'⟩
          · have hs := (fBlok_self 0 (by omega) ps).mp h00
            have he := (fBlok_self 1 (by omega) pe).mp h11
            subst hs; subst he
            have hplen := basitYol_len_ge_two hp1 hxy
            refine Or.inr ⟨p1.length - 1, ?_, by simp at hlen; omega⟩
            exact (hP (p1.length - 1)).mp ⟨p1, hp1, by omega⟩
          · have h0 := h01.2.1
            have h0' := h01'.2.1
            exact (hdisj 0 (mem_of_head? h0) (mem_of_head? h0')).elim
      · rintro (⟨pf, hpf, rfl⟩ | ⟨q, hq, rfl⟩)
        · exact Or.inl ((fBlok_P (pf + 2 + 1)).mpr ⟨pf + 2, List.mem_map.mpr ⟨pf, hpf, rfl⟩, rfl⟩)
        · obtain ⟨p1, hp1, hlen1⟩ := (hP q).mpr hq
          refine Or.inr ⟨p1, [0], [1], hp1,
            Or.inl ⟨(fBlok_self 0 (by omega) [0]).mpr rfl,
                    (fBlok_self 1 (by omega) [1]).mpr rfl⟩,
            by intro v hv; simp at hv; subst hv; simp, by simp; omega⟩
    · intro c
      change (∃ vs : List Nat, BasitCevrim (ikiBlokYapistir K.g (fBlok Kf) K.x K.y 0 1) vs ∧ vs.length = c) ↔
        c ∈ S.C ++ Sf.C ++ ikiliToplam S.P (Sf.P.map (· + 2)) 2
      rw [kc.ikiBlokYapistir_cevrim_iff K.g (fBlok Kf) K.x K.y 0 1 c hKK, hC c, fBlok_C c]
      simp only [List.mem_append, mem_ikiliToplam]
      constructor
      · rintro (h1 | h2 | ⟨p1, p2, hp1, hp2, hl⟩)
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr h2)
        · obtain ⟨k, hk, hlen2⟩ := (fBlok_P p2.length).mp ⟨p2, hp2, rfl⟩
          have hplen := basitYol_len_ge_two hp1 hxy
          refine Or.inr ⟨p1.length - 1, k, ?_, hk, by omega⟩
          exact (hP (p1.length - 1)).mp ⟨p1, hp1, by omega⟩
      · rintro ((h1 | h2) | ⟨q, k, hq, hk, rfl⟩)
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · obtain ⟨p1, hp1, hlen1⟩ := (hP q).mpr hq
          obtain ⟨p2, hp2, hlen2⟩ := (fBlok_P (k + 1)).mpr ⟨k, hk, rfl⟩
          exact Or.inr (Or.inr ⟨p1, p2, hp1, hp2, by omega⟩)
end P2

namespace P3
private theorem mem_ikiliToplam (xs ys : List Nat) (c l : Nat) :
    l ∈ ikiliToplam xs ys c ↔ ∃ x y : Nat, x ∈ xs ∧ y ∈ ys ∧ l = x + y + c := by
  induction xs with
  | nil =>
    simp [ikiliToplam]
  | cons x xs ih =>
    simp only [ikiliToplam, List.mem_append, List.mem_map, ih, List.mem_cons]
    constructor
    · rintro (⟨y, hy, rfl⟩ | ⟨x', y, hx', hy, rfl⟩)
      · exact ⟨x, y, Or.inl rfl, hy, rfl⟩
      · exact ⟨x', y, Or.inr hx', hy, rfl⟩
    · rintro ⟨x', y, rfl | hx', hy, rfl⟩
      · exact Or.inl ⟨y, hy, rfl⟩
      · exact Or.inr ⟨x', y, hx', hy, rfl⟩

private theorem basitYol_len_ge_two {G : Cizge} {x y : Nat} {vs : List Nat}
    (h : BasitYol G x y vs) (hxy : x ≠ y) : 2 ≤ vs.length := by
  obtain ⟨hne, hhead, hlast, _, _, _⟩ := h
  match vs with
  | [] => exact (hne rfl).elim
  | [a] =>
    simp at hhead hlast
    exact (hxy (hhead.symm.trans hlast)).elim
  | _ :: _ :: _ =>
    simp [List.length_cons]

theorem la05b3 : Hedef_LA05b3 := by
  intro _ kc K1 K2 S1 S2 hK1 hK2
  obtain ⟨hG1, hIki1, hP1, hC1⟩ := hK1
  obtain ⟨hG2, hIki2, hP2, hC2⟩ := hK2
  obtain ⟨hB1, hx1, hy1, hxy1, _, _, _⟩ := hG1
  obtain ⟨hB2, hx2, hy2, hxy2, _, _, _⟩ := hG2
  have hKK : KesimKosul K1.g K2.g K1.x K1.y K2.x K2.y :=
    ⟨hB1, hB2, hx1, hy1, hxy1, hx2, hy2, hxy2⟩
  have hKutup1 : KutupIkiBaglantili K1 :=
    (kc.kutupIkiBaglantili_iff K1 hB1 hx1 hy1 hxy1).mp hIki1
  have hKutup2 : KutupIkiBaglantili K2 :=
    (kc.kutupIkiBaglantili_iff K2 hB2 hx2 hy2 hxy2).mp hIki2
  constructor
  · exact kc.halkaKapat_ikiBaglantili K1 K2 hKK hKutup1 hKutup2
  · intro l
    change (∃ vs : List Nat, BasitCevrim (ikiBlokYapistir K1.g K2.g K1.x K1.y K2.x K2.y) vs ∧ vs.length = l) ↔
      (l ∈ S1.C ∨ l ∈ S2.C ∨ l ∈ ikiliToplam S1.P S2.P 2)
    rw [kc.ikiBlokYapistir_cevrim_iff K1.g K2.g K1.x K1.y K2.x K2.y l hKK]
    rw [hC1 l, hC2 l, mem_ikiliToplam]
    constructor
    · rintro (h1 | h2 | ⟨p1, p2, hp1, hp2, hl⟩)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · have hlen1 := basitYol_len_ge_two hp1 hxy1
        have hlen2 := basitYol_len_ge_two hp2 hxy2
        refine Or.inr (Or.inr ⟨p1.length - 1, p2.length - 1, ?_, ?_, by omega⟩)
        · exact (hP1 (p1.length - 1)).mp ⟨p1, hp1, by omega⟩
        · exact (hP2 (p2.length - 1)).mp ⟨p2, hp2, by omega⟩
    · rintro (h1 | h2 | ⟨p, q, hp, hq, hl⟩)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · obtain ⟨p1, hp1, hlen1⟩ := (hP1 p).mpr hp
        obtain ⟨p2, hp2, hlen2⟩ := (hP2 q).mpr hq
        exact Or.inr (Or.inr ⟨p1, p2, hp1, hp2, by omega⟩)
end P3

end LA05b_Ic

/-- LA05 Parça (ii): Ortak 2-kenar-kesimi ayrışım çekirdeği (`LA05b-Ortak`), altı sonlu kapağın
    karar verilebilir yol/çevrim/2-bağlantılılık sertifikaları (`LA05b-1`), `ekleAtom` yol–çevrim
    korunumu (`LA05b-2`) ve `halkaKapat` tayf/2-bağlantılılık kapanışı (`LA05b-3`) birleşimi. -/
theorem LA05b : Hedef_LA05b :=
  LA05b_Ic.birlestir_kontrat
    LA05b_Ic.DY.dereceYardimci
    LA05b_Ic.Ortak.kesimCekirdek
    LA05b_Ic.P1.la05b1
    LA05b_Ic.P2.la05b2
    LA05b_Ic.P3.la05b3

end KolL
