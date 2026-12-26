import KolL.CizgeIfade

namespace KolL

private theorem genislik_nil : genislik [] = 0 := rfl

private theorem genislik_cons (a : Atom) (l : List Atom) :
    genislik (a :: l) = a.w + genislik l := by
  simp [genislik]

private theorem mem_ikiliToplam {xs ys : List Nat} {c z : Nat} :
    z ∈ ikiliToplam xs ys c ↔ ∃ x ∈ xs, ∃ y ∈ ys, z = x + y + c := by
  induction xs with
  | nil =>
    simp [ikiliToplam]
  | cons x rest ih =>
    simp only [ikiliToplam, List.mem_append, List.mem_map, ih, List.mem_cons]
    constructor
    · rintro (⟨y, hy, rfl⟩ | ⟨x', hx', y, hy, rfl⟩)
      · exact ⟨x, Or.inl rfl, y, hy, by omega⟩
      · exact ⟨x', Or.inr hx', y, hy, rfl⟩
    · rintro ⟨x', rfl | hx', y, hy, rfl⟩
      · exact Or.inl ⟨y, hy, by omega⟩
      · exact Or.inr ⟨x', hx', y, hy, rfl⟩

private theorem mem_imzaKatla_P (S1 : Kapak) (d : List Atom) (r : Nat) :
    r ∈ (imzaKatla S1 d).P ↔
      (∃ p ∈ S1.P, r = p + genislik d) ∨
      (∃ (pre : List Atom) (a : Atom) (post : List Atom) (k : Nat),
        d = pre ++ a :: post ∧ k ∈ a.kappa ∧ r = k + genislik post) := by
  induction d generalizing S1 with
  | nil =>
    simp only [imzaKatla, genislik_nil, Nat.add_zero]
    constructor
    · intro hr
      exact Or.inl ⟨r, hr, rfl⟩
    · rintro (⟨p, hp, rfl⟩ | ⟨pre, a, post, k, hd, _, _⟩)
      · exact hp
      · cases pre <;> simp at hd
  | cons a0 rest ih =>
    simp only [imzaKatla]
    rw [ih (imzaAdim S1 a0)]
    simp only [imzaAdim, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨p', hp' | ⟨p, hp, rfl⟩, rfl⟩ | ⟨pre1, a, post, k, hrest, hk, rfl⟩)
      · exact Or.inr ⟨[], a0, rest, p', rfl, hp', rfl⟩
      · refine Or.inl ⟨p, hp, ?_⟩
        rw [genislik_cons]; omega
      · exact Or.inr ⟨a0 :: pre1, a, post, k, by rw [hrest]; rfl, hk, rfl⟩
    · rintro (⟨p, hp, rfl⟩ | ⟨pre, a, post, k, hd, hk, rfl⟩)
      · refine Or.inl ⟨p + a0.w, Or.inr ⟨p, hp, rfl⟩, ?_⟩
        rw [genislik_cons]; omega
      · cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hd
          rcases hd with ⟨rfl, rfl⟩
          exact Or.inl ⟨k, Or.inl hk, rfl⟩
        | cons y pre1 =>
          simp only [List.cons_append, List.cons.injEq] at hd
          rcases hd with ⟨rfl, hrest⟩
          exact Or.inr ⟨pre1, a, post, k, hrest, hk, rfl⟩

private theorem mem_imzaKatla_C (S1 : Kapak) (d : List Atom) (l : Nat) :
    l ∈ (imzaKatla S1 d).C ↔
      l ∈ S1.C ∨
      (∃ a : Atom, a ∈ d ∧ l ∈ a.ic) ∨
      (∃ (pre : List Atom) (a : Atom) (post : List Atom) (k p : Nat),
        d = pre ++ a :: post ∧ k ∈ a.kappa ∧ p ∈ S1.P ∧ l = p + 2 + genislik pre + k) ∨
      (∃ (pre : List Atom) (a : Atom) (mid : List Atom) (b : Atom) (post : List Atom) (ka kb : Nat),
        d = pre ++ a :: (mid ++ b :: post) ∧ ka ∈ a.kappa ∧ kb ∈ b.kappa ∧
        l = 2 + ka + kb + genislik mid) := by
  induction d generalizing S1 with
  | nil =>
    simp only [imzaKatla]
    constructor
    · intro hl
      exact Or.inl hl
    · rintro (hl | ⟨a, ha, _⟩ | ⟨pre, _, _, _, _, hd, _⟩ | ⟨pre, _, _, _, _, _, _, hd, _⟩)
      · exact hl
      · simp at ha
      · cases pre <;> simp at hd
      · cases pre <;> simp at hd
  | cons a0 rest ih =>
    simp only [imzaKatla]
    rw [ih (imzaAdim S1 a0)]
    simp only [imzaAdim, List.mem_append, List.mem_map, mem_ikiliToplam]
    constructor
    · rintro (((hl1 | hic0) | ⟨p, hp, k, hk, rfl⟩) |
              ⟨a, ha, hic⟩ |
              ⟨pre1, b, post, kb, p', hrest, hkb, hp0 | ⟨p, hp, rfl⟩, rfl⟩ |
              ⟨pre1, a, mid, b, post, ka, kb, hrest, hka, hkb, rfl⟩)
      · exact Or.inl hl1
      · exact Or.inr (Or.inl ⟨a0, by simp, hic0⟩)
      · refine Or.inr (Or.inr (Or.inl ⟨[], a0, rest, k, p, rfl, hk, hp, ?_⟩))
        rw [genislik_nil]; omega
      · exact Or.inr (Or.inl ⟨a, by simp [ha], hic⟩)
      · refine Or.inr (Or.inr (Or.inr ⟨[], a0, pre1, b, post, p', kb, ?_, hp0, hkb, ?_⟩))
        · rw [hrest]; rfl
        · omega
      · refine Or.inr (Or.inr (Or.inl ⟨a0 :: pre1, b, post, kb, p, ?_, hkb, hp, ?_⟩))
        · rw [hrest]; rfl
        · rw [genislik_cons]; omega
      · refine Or.inr (Or.inr (Or.inr ⟨a0 :: pre1, a, mid, b, post, ka, kb, ?_, hka, hkb, rfl⟩))
        rw [hrest]; rfl
    · rintro (hl1 |
              ⟨a, ha, hic⟩ |
              ⟨pre, b, post, kb, p, hd, hkb, hp, rfl⟩ |
              ⟨pre, a, mid, b, post, ka, kb, hd, hka, hkb, rfl⟩)
      · exact Or.inl (Or.inl (Or.inl hl1))
      · simp only [List.mem_cons] at ha
        rcases ha with rfl | haRest
        · exact Or.inl (Or.inl (Or.inr hic))
        · exact Or.inr (Or.inl ⟨a, haRest, hic⟩)
      · cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hd
          rcases hd with ⟨rfl, rfl⟩
          refine Or.inl (Or.inr ⟨p, hp, kb, hkb, ?_⟩)
          rw [genislik_nil]; omega
        | cons y pre1 =>
          simp only [List.cons_append, List.cons.injEq] at hd
          rcases hd with ⟨rfl, hrest⟩
          refine Or.inr (Or.inr (Or.inl ⟨pre1, b, post, kb, p + a0.w, hrest, hkb,
            Or.inr ⟨p, hp, rfl⟩, ?_⟩))
          rw [genislik_cons]; omega
      · cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hd
          rcases hd with ⟨rfl, hrest⟩
          refine Or.inr (Or.inr (Or.inl ⟨mid, b, post, kb, ka, hrest, hkb, Or.inl hka, ?_⟩))
          omega
        | cons y pre1 =>
          simp only [List.cons_append, List.cons.injEq] at hd
          rcases hd with ⟨rfl, hrest⟩
          exact Or.inr (Or.inr (Or.inr ⟨pre1, a, mid, b, post, ka, kb, hrest, hka, hkb, rfl⟩))

private theorem katla_iff_uzunluk (S1 S2 : Kapak) (d : List Atom) (l : Nat) :
    KatlaUzunluk S1 S2 d l ↔ Uzunluk S1 S2 d l := by
  unfold KatlaUzunluk Uzunluk
  rw [mem_imzaKatla_C, mem_ikiliToplam]
  constructor
  · rintro ((hc1 | h2 | h3 | h1) | hc2 | ⟨r, hr, p', hp', rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc1)))))
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc2)))))
    · rw [mem_imzaKatla_P] at hr
      rcases hr with ⟨p, hp, rfl⟩ | ⟨pre, a, post, k, hd, hk, rfl⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, p', hp, hp', by omega⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨pre, a, post, k, p', hd, hk, hp', by omega⟩)))
  · rintro (h1 | h2 | h3 | ⟨pre, a, post, k, p', hd, hk, hp', rfl⟩ |
            ⟨p, p', hp, hp', rfl⟩ | hc1 | hc2)
    · exact Or.inl (Or.inr (Or.inr (Or.inr h1)))
    · exact Or.inl (Or.inr (Or.inl h2))
    · exact Or.inl (Or.inr (Or.inr (Or.inl h3)))
    · refine Or.inr (Or.inr ⟨k + genislik post, ?_, p', hp', by omega⟩)
      rw [mem_imzaKatla_P]
      exact Or.inr ⟨pre, a, post, k, hd, hk, rfl⟩
    · refine Or.inr (Or.inr ⟨p + genislik d, ?_, p', hp', by omega⟩)
      rw [mem_imzaKatla_P]
      exact Or.inl ⟨p, hp, rfl⟩
    · exact Or.inl (Or.inl hc1)
    · exact Or.inr (Or.inl hc2)

private theorem zincirKatla_imza (hb : Hedef_LA05b_Govde)
    (K : SomutKapak) (S : Kapak) (as : List SomutAtom)
    (hK : KapakImzaDogru K S) (has : ∀ A : SomutAtom, A ∈ as → TamAtom A) :
    KapakImzaDogru (zincirKatla K as) (imzaKatla S (as.map SomutAtom.toAtom)) := by
  induction as generalizing K S with
  | nil =>
    simp [zincirKatla, imzaKatla]
    exact hK
  | cons A rest ih =>
    simp only [zincirKatla, List.map_cons, imzaKatla]
    have hKA := hb.2.1 K S A hK (has A (by simp))
    exact ih (ekleAtom K A) (imzaAdim S A.toAtom) hKA (fun B hB => has B (by simp [hB]))

private theorem izinli_tamAtom_somut (hb : Hedef_LA05b_Govde) (d : List Atom)
    (hd : ∀ a : Atom, a ∈ d →
      (a = Q ∨ a = R ∨ a = F [2, 3] [3, 4] ∨ a = F [2, 6, 7] [3, 4, 6, 7])) :
    ∃ as : List SomutAtom,
      (∀ A : SomutAtom, A ∈ as → GecerliAtom A) ∧
      (∀ A : SomutAtom, A ∈ as → TamAtom A) ∧
      as.map SomutAtom.toAtom = d := by
  rcases hb.1 with ⟨hElmas, hS8, _, _, _, _⟩
  induction d with
  | nil =>
    exact ⟨[], fun _ h => by simp at h, fun _ h => by simp at h, rfl⟩
  | cons a rest ih =>
    rcases ih (fun b hmem => hd b (by simp [hmem])) with ⟨asRest, hgR, htR, hmR⟩
    rcases hd a (by simp) with rfl | rfl | rfl | rfl
    · refine ⟨SomutAtom.sQ :: asRest, ?_, ?_, by simp [SomutAtom.toAtom, hmR]⟩
      · intro B hB
        rcases List.mem_cons.mp hB with rfl | hB
        · trivial
        · exact hgR B hB
      · intro B hB
        rcases List.mem_cons.mp hB with rfl | hB
        · trivial
        · exact htR B hB
    · refine ⟨SomutAtom.sR :: asRest, ?_, ?_, by simp [SomutAtom.toAtom, hmR]⟩
      · intro B hB
        rcases List.mem_cons.mp hB with rfl | hB
        · trivial
        · exact hgR B hB
      · intro B hB
        rcases List.mem_cons.mp hB with rfl | hB
        · trivial
        · exact htR B hB
    · refine ⟨SomutAtom.sF somut_elmas elmas :: asRest, ?_, ?_,
        by simp [SomutAtom.toAtom, elmas, hmR]⟩
      · intro B hB
        rcases List.mem_cons.mp hB with rfl | hB
        · exact hElmas.1
        · exact hgR B hB
      · intro B hB
        rcases List.mem_cons.mp hB with rfl | hB
        · exact hElmas
        · exact htR B hB
    · refine ⟨SomutAtom.sF somut_S8 S8_kapak :: asRest, ?_, ?_,
        by simp [SomutAtom.toAtom, S8_kapak, hmR]⟩
      · intro B hB
        rcases List.mem_cons.mp hB with rfl | hB
        · exact hS8.1
        · exact hgR B hB
      · intro B hB
        rcases List.mem_cons.mp hB with rfl | hB
        · exact hS8
        · exact htR B hB

/-- LA05 Parça (iii): Tümevarımlı katlama uzunluk formülü kilitli `KolL.Uzunluk` yüklemine
    iki yönlü denktir ve Parça (ii) ile birleştiğinde Önerme 2.1′'in somut çizge eşliğini verir. -/
theorem LA05c : Hedef_LA05c := by
  refine ⟨katla_iff_uzunluk, ?_⟩
  intro ha hb_fn S1 S2 d hiz
  have hb : Hedef_LA05b_Govde := hb_fn ha
  rcases hb.1 with ⟨hElmas, _, hH1, hK10, hK9a, hK9b⟩
  rcases hiz with ⟨hS1, hS2, hd⟩
  have hK1 : ∃ K1 : SomutKapak, KapakImzaDogru K1 S1 ∧ 4 ≤ K1.g.n := by
    rcases hS1 with rfl | rfl | rfl
    · exact ⟨somut_elmas, hElmas, by decide⟩
    · exact ⟨somut_H1, hH1, by decide⟩
    · exact ⟨somut_kap9a, hK9a, by decide⟩
  have hK2 : ∃ K2 : SomutKapak, KapakImzaDogru K2 S2 ∧ 4 ≤ K2.g.n := by
    rcases hS2 with rfl | rfl | rfl
    · exact ⟨somut_elmas, hElmas, by decide⟩
    · exact ⟨somut_kap10, hK10, by decide⟩
    · exact ⟨somut_kap9b, hK9b, by decide⟩
  rcases hK1 with ⟨K1, hi1, hn1⟩
  rcases hK2 with ⟨K2, hi2, hn2⟩
  rcases izinli_tamAtom_somut hb d hd with ⟨as, hgecA, htamA, hmap⟩
  rcases ha.2.1 K1 K2 as hi1.1 hi2.1 hgecA with ⟨hbas, hkub, hboy⟩
  have hKL := zincirKatla_imza hb K1 S1 as hi1 htamA
  rcases hb.2.2 (zincirKatla K1 as) K2 (imzaKatla S1 (as.map SomutAtom.toAtom)) S2 hKL hi2 with
    ⟨hiki, hcev⟩
  refine ⟨zincirKur K1 as K2, hbas, hkub, hiki, ?_, ?_⟩
  · rw [hmap] at hboy
    omega
  · intro l
    rw [zincirKur, hcev l, hmap]
    exact katla_iff_uzunluk S1 S2 d l

end KolL
