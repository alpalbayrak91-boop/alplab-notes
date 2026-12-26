import KolL.Ifade

namespace KolL

private abbrev FS8 : Atom := F [2, 6, 7] [3, 4, 6, 7]

private theorem genislik_cons (a : Atom) (l : List Atom) :
    genislik (a :: l) = a.w + genislik l := by
  simp [genislik]

private theorem genislik_append (l1 l2 : List Atom) :
    genislik (l1 ++ l2) = genislik l1 + genislik l2 := by
  induction l1 with
  | nil => simp [genislik]
  | cons a xs ih =>
    simp [genislik_cons, ih, Nat.add_assoc]

private theorem genislik_tekrar_P (s : Nat) :
    genislik (tekrar s [Q, FS8, Q]) = 10 * s := by
  induction s with
  | zero => simp [tekrar, genislik]
  | succ s ih =>
    rw [tekrar, genislik_append, ih]
    have hP : genislik [Q, FS8, Q] = 10 := by simp [genislik, Q, FS8, F]
    rw [hP]
    omega

private theorem append_eq_append_cons {α : Type} {l1 l2 pre post : List α} {a : α}
    (h : l1 ++ l2 = pre ++ a :: post) :
    (∃ post1, l1 = pre ++ a :: post1 ∧ post = post1 ++ l2) ∨
    (∃ pre2, pre = l1 ++ pre2 ∧ l2 = pre2 ++ a :: post) := by
  induction l1 generalizing pre with
  | nil =>
    exact Or.inr ⟨pre, rfl, h⟩
  | cons x xs ih =>
    cases pre with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact Or.inl ⟨xs, rfl, rfl⟩
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, htail⟩
      rcases ih htail with ⟨post1, h1, h2⟩ | ⟨pre2, h1, h2⟩
      · exact Or.inl ⟨post1, by rw [h1]; rfl, h2⟩
      · exact Or.inr ⟨pre2, by rw [h1]; rfl, h2⟩

private theorem mem_tekrar_P {s : Nat} {a : Atom}
    (h : a ∈ tekrar s [Q, FS8, Q]) : a = Q ∨ a = FS8 := by
  induction s with
  | zero => simp [tekrar] at h
  | succ s ih =>
    simp only [tekrar, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (rfl | rfl | rfl) | htail
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact ih htail

private theorem split_tekrar_P {s : Nat} {pre post : List Atom} {a : Atom}
    (h : tekrar s [Q, FS8, Q] = pre ++ a :: post) :
    (a = Q ∧ genislik pre % 5 = 0 ∧ genislik post % 5 = 1) ∨
    (a = FS8 ∧ genislik pre % 5 = 4 ∧ genislik post % 5 = 4) ∨
    (a = Q ∧ genislik pre % 5 = 1 ∧ genislik post % 5 = 0) := by
  induction s generalizing pre post with
  | zero =>
    cases pre <;> simp [tekrar] at h
  | succ s ih =>
    simp only [tekrar] at h
    rcases append_eq_append_cons h with ⟨post1, h1, hpost⟩ | ⟨pre2, hpre, h2⟩
    · cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h1
        rcases h1 with ⟨rfl, rfl⟩
        left
        refine ⟨rfl, rfl, ?_⟩
        rw [hpost, genislik_append, genislik_tekrar_P]
        have hFQ : genislik [FS8, Q] = 6 := by simp [genislik, FS8, F, Q]
        rw [hFQ]
        omega
      | cons y ys =>
        cases ys with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at h1
          rcases h1 with ⟨rfl, rfl, rfl⟩
          right; left
          refine ⟨rfl, ?_, ?_⟩
          · simp [genislik, Q]
          · rw [hpost, genislik_append, genislik_tekrar_P]
            have hQ : genislik [Q] = 4 := by simp [genislik, Q]
            rw [hQ]
            omega
        | cons z zs =>
          cases zs with
          | nil =>
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at h1
            rcases h1 with ⟨rfl, rfl, rfl, rfl⟩
            right; right
            refine ⟨rfl, ?_, ?_⟩
            · simp [genislik, Q, FS8, F]
            · rw [hpost, List.nil_append, genislik_tekrar_P]
              omega
          | cons w ws =>
            simp at h1
    · have hP : genislik [Q, FS8, Q] = 10 := by simp [genislik, Q, FS8, F]
      rcases ih h2 with ⟨rfl, hpre2, hpost2⟩ | ⟨rfl, hpre2, hpost2⟩ | ⟨rfl, hpre2, hpost2⟩
      · left; refine ⟨rfl, ?_, hpost2⟩; rw [hpre, genislik_append, hP]; omega
      · right; left; refine ⟨rfl, ?_, hpost2⟩; rw [hpre, genislik_append, hP]; omega
      · right; right; refine ⟨rfl, ?_, hpost2⟩; rw [hpre, genislik_append, hP]; omega

/-- Teorem 3.8 (k = 5): D ⊗ (Q F(S_8) Q)^s ⊗ D çizgesinde uzunluğu 5'e bölünen çevrim yok. -/
theorem T38 : Hedef_T38 := by
  intro s l huz
  rcases huz with h1 | h2 | h3 | h4 | h5 | h6 | h7
  · -- (1) Zincir içi çevrim
    rcases h1 with ⟨pre, a, mid, b, post, ka, kb, hd, hka, hkb, hlen⟩
    have ha := split_tekrar_P hd
    have hd_b : tekrar s [Q, FS8, Q] = (pre ++ a :: mid) ++ b :: post := by
      rw [hd, List.append_assoc, List.cons_append]
    have hb := split_tekrar_P hd_b
    have hmid : genislik (pre ++ a :: mid) = genislik pre + a.w + genislik mid := by
      rw [genislik_append, genislik_cons]
      omega
    have hQw : Q.w = 4 := rfl
    have hFw : FS8.w = 2 := rfl
    rcases ha with ⟨rfl, hpre, _⟩ | ⟨rfl, hpre, _⟩ | ⟨rfl, hpre, _⟩ <;>
      rcases hb with ⟨rfl, hpreb, _⟩ | ⟨rfl, hpreb, _⟩ | ⟨rfl, hpreb, _⟩
    · rw [hQw] at hmid; simp [Q] at hka hkb; omega
    · rw [hQw] at hmid; simp [Q, FS8, F] at hka hkb; rcases hkb with rfl | rfl | rfl <;> omega
    · rw [hQw] at hmid; simp [Q] at hka hkb; omega
    · rw [hFw] at hmid; simp [Q, FS8, F] at hka hkb; rcases hka with rfl | rfl | rfl <;> omega
    · rw [hFw] at hmid; simp [FS8, F] at hka hkb
      rcases hka with rfl | rfl | rfl <;> rcases hkb with rfl | rfl | rfl <;> omega
    · rw [hFw] at hmid; simp [Q, FS8, F] at hka hkb; rcases hka with rfl | rfl | rfl <;> omega
    · rw [hQw] at hmid; simp [Q] at hka hkb; omega
    · rw [hQw] at hmid; simp [Q, FS8, F] at hka hkb; rcases hkb with rfl | rfl | rfl <;> omega
    · rw [hQw] at hmid; simp [Q] at hka hkb; omega
  · -- (2) Atomun kendi iç çevrimi
    rcases h2 with ⟨a, hamem, hic⟩
    rcases mem_tekrar_P hamem with rfl | rfl
    · simp [Q] at hic; omega
    · simp [FS8, F] at hic; rcases hic with rfl | rfl | rfl | rfl <;> omega
  · -- (3) Sol kapaktan a atomuna
    rcases h3 with ⟨pre, a, post, k, p, hd, hk, hp, hlen⟩
    simp [elmas] at hp
    rcases split_tekrar_P hd with ⟨rfl, hpre, _⟩ | ⟨rfl, hpre, _⟩ | ⟨rfl, hpre, _⟩
    · simp [Q] at hk; rcases hp with rfl | rfl <;> omega
    · simp [FS8, F] at hk; rcases hk with rfl | rfl | rfl <;> rcases hp with rfl | rfl <;> omega
    · simp [Q] at hk; rcases hp with rfl | rfl <;> omega
  · -- (4) a atomundan sağ kapağa
    rcases h4 with ⟨pre, a, post, k, p, hd, hk, hp, hlen⟩
    simp [elmas] at hp
    rcases split_tekrar_P hd with ⟨rfl, _, hpost⟩ | ⟨rfl, _, hpost⟩ | ⟨rfl, _, hpost⟩
    · simp [Q] at hk; rcases hp with rfl | rfl <;> omega
    · simp [FS8, F] at hk; rcases hk with rfl | rfl | rfl <;> rcases hp with rfl | rfl <;> omega
    · simp [Q] at hk; rcases hp with rfl | rfl <;> omega
  · -- (5) İki kapak arasında tam geçiş
    rcases h5 with ⟨p, p', hp, hp', hlen⟩
    simp [elmas] at hp hp'
    rw [genislik_tekrar_P] at hlen
    rcases hp with rfl | rfl <;> rcases hp' with rfl | rfl <;> omega
  · -- (6) Sol kapak iç çevrimi
    simp [elmas] at h6
    rcases h6 with rfl | rfl <;> omega
  · -- (7) Sağ kapak iç çevrimi
    simp [elmas] at h7
    rcases h7 with rfl | rfl <;> omega

end KolL
