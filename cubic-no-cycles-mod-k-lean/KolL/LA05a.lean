import KolL.CizgeIfade

namespace KolL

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

private def herkesDerece3 : Cizge → Nat → Nat → Nat → Bool
  | _, _, _, 0 => true
  | G, x, y, m + 1 =>
    (if m = x ∨ m = y then true else decide (derece G m = 3)) && herkesDerece3 G x y m

private theorem herkesDerece3_sound (G : Cizge) (x y m : Nat)
    (h : herkesDerece3 G x y m = true) :
    ∀ u, u < m → u ≠ x → u ≠ y → derece G u = 3 := by
  induction m with
  | zero =>
    intro u hu
    omega
  | succ m ih =>
    simp only [herkesDerece3, Bool.and_eq_true] at h
    rcases h with ⟨htop, hrest⟩
    intro u hu hux huy
    if hum : u = m then
      subst hum
      have hnot : ¬ (u = x ∨ u = y) := by
        rintro (rfl | rfl)
        · exact hux rfl
        · exact huy rfl
      simp [hnot] at htop
      exact htop
    else
      exact ih hrest u (by omega) hux huy

private def kapakKontrol (n : Nat) (es : List (Nat × Nat)) (x y : Nat) : Bool :=
  let G := kenarListesinden n es
  decide (x < n ∧ y < n ∧ x ≠ y ∧ derece G x = 2 ∧ derece G y = 2) &&
    herkesDerece3 G x y n

private theorem gecerliKapak_of_kontrol (n : Nat) (es : List (Nat × Nat)) (x y : Nat)
    (h : kapakKontrol n es x y = true) :
    GecerliKapak ⟨kenarListesinden n es, x, y⟩ := by
  simp only [kapakKontrol, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hx, hy, hxy, hdx, hdy⟩, hall⟩
  exact ⟨kenarListesinden_basit n es, hx, hy, hxy, hdx, hdy,
    herkesDerece3_sound (kenarListesinden n es) x y n hall⟩

private theorem somut_elmas_gecerli : GecerliKapak somut_elmas :=
  gecerliKapak_of_kontrol _ _ _ _ rfl

private theorem somut_S8_gecerli : GecerliKapak somut_S8 :=
  gecerliKapak_of_kontrol _ _ _ _ rfl

private theorem somut_H1_gecerli : GecerliKapak somut_H1 :=
  gecerliKapak_of_kontrol _ _ _ _ rfl

private theorem somut_kap10_gecerli : GecerliKapak somut_kap10 :=
  gecerliKapak_of_kontrol _ _ _ _ rfl

private theorem somut_kap9a_gecerli : GecerliKapak somut_kap9a :=
  gecerliKapak_of_kontrol _ _ _ _ rfl

private theorem somut_kap9b_gecerli : GecerliKapak somut_kap9b :=
  gecerliKapak_of_kontrol _ _ _ _ rfl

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

private theorem ikiBlokYapistir_basit {G1 G2 : Cizge} {x1 y1 x2 y2 : Nat}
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

private theorem halkaKapat_basit_kubik {K1 K2 : SomutKapak}
    (h1 : GecerliKapak K1) (h2 : GecerliKapak K2) :
    Basit (halkaKapat K1 K2) ∧ Kubik (halkaKapat K1 K2) := by
  rcases h1 with ⟨hb1, hx1, hy1, hxy1, hdx1, hdy1, ho1⟩
  rcases h2 with ⟨hb2, hx2, hy2, hxy2, hdx2, hdy2, ho2⟩
  refine ⟨ikiBlokYapistir_basit hb1 hb2, ?_⟩
  intro u hu
  change u < K1.g.n + K2.g.n at hu
  if hu1 : u < K1.g.n then
    unfold halkaKapat
    rw [ikiBlokYapistir_derece_sol hu1 hxy1 hx2 hy2]
    if hux : u = K1.x then
      subst hux; simp [hdx1]
    else if huy : u = K1.y then
      subst huy; simp [hux, hdy1]
    else
      have h3 := ho1 u hu1 hux huy
      simp [hux, huy, h3]
  else
    have hj : u - K1.g.n < K2.g.n := by omega
    have hueq : u = K1.g.n + (u - K1.g.n) := by omega
    rw [hueq]
    unfold halkaKapat
    rw [ikiBlokYapistir_derece_sag hj hx1 hy1 hxy2]
    if hjx : u - K1.g.n = K2.x then
      rw [hjx]; simp [hdx2]
    else if hjy : u - K1.g.n = K2.y then
      rw [hjy]; simp [hxy2.symm, hdy2]
    else
      have h3 := ho2 (u - K1.g.n) hj hjx hjy
      simp [hjx, hjy, h3]

private theorem ekleQ_gecerli {K : SomutKapak} (h : GecerliKapak K) :
    GecerliKapak (ekleQ K) := by
  rcases h with ⟨hb, hx, hy, hxy, hdx, hdy, ho⟩
  have hqb : Basit qBlok := kenarListesinden_basit 4 _
  have hqd0 : derece qBlok 0 = 2 := rfl
  have hqd1 : derece qBlok 1 = 2 := rfl
  have hqd2 : derece qBlok 2 = 2 := rfl
  have hqd3 : derece qBlok 3 = 2 := rfl
  have hqn : qBlok.n = 4 := rfl
  refine ⟨ikiBlokYapistir_basit hb hqb, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  refine ⟨ikiBlokYapistir_basit hb hrb, ?_, ?_, ?_, ?_, ?_, ?_⟩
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

private theorem bosIkiBlok_basit : Basit bosIkiBlok := by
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
  refine ⟨ikiBlokYapistir_basit bosIkiBlok_basit hfb, rfl, ?_, ?_, ?_⟩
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
  refine ⟨ikiBlokYapistir_basit hb hfb, ?_, ?_, ?_, ?_, ?_, ?_⟩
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

private theorem genislik_cons (a : Atom) (l : List Atom) :
    genislik (a :: l) = a.w + genislik l := by
  simp [genislik]

private theorem ekleAtom_gecerli_ve_boy {K : SomutKapak} {A : SomutAtom}
    (hK : GecerliKapak K) (hA : GecerliAtom A) :
    GecerliKapak (ekleAtom K A) ∧ K.g.n + A.toAtom.w ≤ (ekleAtom K A).g.n := by
  cases A with
  | sQ =>
    refine ⟨ekleQ_gecerli hK, ?_⟩
    change K.g.n + 4 ≤ K.g.n + 4
    omega
  | sR =>
    refine ⟨ekleR_gecerli hK, ?_⟩
    change K.g.n + 2 ≤ K.g.n + 2
    omega
  | sF Kf S =>
    refine ⟨ekleF_gecerli hK hA, ?_⟩
    change K.g.n + 2 ≤ K.g.n + (2 + Kf.g.n)
    omega

private theorem zincirKatla_gecerli_ve_boy (K : SomutKapak) (as : List SomutAtom)
    (hK : GecerliKapak K) (has : ∀ A : SomutAtom, A ∈ as → GecerliAtom A) :
    GecerliKapak (zincirKatla K as) ∧
      K.g.n + genislik (as.map SomutAtom.toAtom) ≤ (zincirKatla K as).g.n := by
  induction as generalizing K with
  | nil =>
    simp [zincirKatla, genislik]
    exact hK
  | cons A rest ih =>
    have hA : GecerliAtom A := has A (by simp)
    rcases ekleAtom_gecerli_ve_boy hK hA with ⟨hKA, hboyA⟩
    rcases ih (ekleAtom K A) hKA (fun B hB => has B (by simp [hB])) with ⟨hfin, hboyRest⟩
    refine ⟨hfin, ?_⟩
    simp only [List.map_cons, genislik_cons, zincirKatla]
    omega

private theorem izinli_atomlar_somut (d : List Atom)
    (hd : ∀ a : Atom, a ∈ d →
      (a = Q ∨ a = R ∨ a = F [2, 3] [3, 4] ∨ a = F [2, 6, 7] [3, 4, 6, 7])) :
    ∃ as : List SomutAtom,
      (∀ A : SomutAtom, A ∈ as → GecerliAtom A) ∧ as.map SomutAtom.toAtom = d := by
  induction d with
  | nil =>
    exact ⟨[], fun _ h => by simp at h, rfl⟩
  | cons a rest ih =>
    rcases ih (fun b hb => hd b (by simp [hb])) with ⟨asRest, hgecRest, hmapRest⟩
    rcases hd a (by simp) with rfl | rfl | rfl | rfl
    · refine ⟨SomutAtom.sQ :: asRest, ?_, ?_⟩
      · intro B hB; simp at hB; rcases hB with rfl | hB
        · trivial
        · exact hgecRest B hB
      · simp [SomutAtom.toAtom, hmapRest]
    · refine ⟨SomutAtom.sR :: asRest, ?_, ?_⟩
      · intro B hB; simp at hB; rcases hB with rfl | hB
        · trivial
        · exact hgecRest B hB
      · simp [SomutAtom.toAtom, hmapRest]
    · refine ⟨SomutAtom.sF somut_elmas elmas :: asRest, ?_, ?_⟩
      · intro B hB; simp at hB; rcases hB with rfl | hB
        · exact somut_elmas_gecerli
        · exact hgecRest B hB
      · simp [SomutAtom.toAtom, elmas, hmapRest]
    · refine ⟨SomutAtom.sF somut_S8 S8_kapak :: asRest, ?_, ?_⟩
      · intro B hB; simp at hB; rcases hB with rfl | hB
        · exact somut_S8_gecerli
        · exact hgecRest B hB
      · simp [SomutAtom.toAtom, S8_kapak, hmapRest]

/-- LA05 Parça (i): Açık çizge kurucusu her geçerli kapak/atom dizisi için basit ve kübik çizge üretir,
    altı taban 2-kutuplu geçerlidir ve izinli her soyut zincir somut basit kübik çizge olarak gerçekleşir. -/
theorem LA05a : Hedef_LA05a := by
  refine ⟨⟨somut_elmas_gecerli, somut_S8_gecerli, somut_H1_gecerli,
           somut_kap10_gecerli, somut_kap9a_gecerli, somut_kap9b_gecerli⟩, ?_, ?_⟩
  · intro K1 K2 as h1 h2 has
    rcases zincirKatla_gecerli_ve_boy K1 as h1 has with ⟨hKL, hboyL⟩
    rcases halkaKapat_basit_kubik hKL h2 with ⟨hbas, hkub⟩
    refine ⟨hbas, hkub, ?_⟩
    have hn : (zincirKur K1 as K2).n = (zincirKatla K1 as).g.n + K2.g.n := rfl
    omega
  · intro S1 S2 d hiz
    rcases hiz with ⟨hS1, hS2, hd⟩
    have hK1 : ∃ K1 : SomutKapak, GecerliKapak K1 ∧ 4 ≤ K1.g.n := by
      rcases hS1 with rfl | rfl | rfl
      · exact ⟨somut_elmas, somut_elmas_gecerli, by decide⟩
      · exact ⟨somut_H1, somut_H1_gecerli, by decide⟩
      · exact ⟨somut_kap9a, somut_kap9a_gecerli, by decide⟩
    have hK2 : ∃ K2 : SomutKapak, GecerliKapak K2 ∧ 4 ≤ K2.g.n := by
      rcases hS2 with rfl | rfl | rfl
      · exact ⟨somut_elmas, somut_elmas_gecerli, by decide⟩
      · exact ⟨somut_kap10, somut_kap10_gecerli, by decide⟩
      · exact ⟨somut_kap9b, somut_kap9b_gecerli, by decide⟩
    rcases hK1 with ⟨K1, hg1, hn1⟩
    rcases hK2 with ⟨K2, hg2, hn2⟩
    rcases izinli_atomlar_somut d hd with ⟨as, has, hmap⟩
    rcases zincirKatla_gecerli_ve_boy K1 as hg1 has with ⟨hKL, hboyL⟩
    rcases halkaKapat_basit_kubik hKL hg2 with ⟨hbas, hkub⟩
    refine ⟨K1, K2, as, hg1, hg2, has, hmap, hbas, hkub, ?_⟩
    have hn : (zincirKur K1 as K2).n = (zincirKatla K1 as).g.n + K2.g.n := rfl
    rw [hmap] at hboyL
    omega

end KolL
