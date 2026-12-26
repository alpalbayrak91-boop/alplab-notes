import KolL.Ifade2

namespace KolL

private theorem genislik_cons (a : Atom) (l : List Atom) :
    genislik (a :: l) = a.w + genislik l := by
  simp [genislik]

private theorem genislik_append (l1 l2 : List Atom) :
    genislik (l1 ++ l2) = genislik l1 + genislik l2 := by
  induction l1 with
  | nil => simp [genislik]
  | cons a xs ih =>
    simp [genislik_cons, ih, Nat.add_assoc]

private theorem genislik_B9 :
    genislik [R, Q, R, Q, R] = 14 := by
  simp [genislik, Q, R]

private theorem genislik_tekrar_P9 (s : Nat) :
    genislik (tekrar s [Q, R, Q, R, Q, R]) = 18 * s := by
  induction s with
  | zero => simp [tekrar, genislik]
  | succ s ih =>
    rw [tekrar, genislik_append, ih]
    have hP : genislik [Q, R, Q, R, Q, R] = 18 := by simp [genislik, Q, R]
    rw [hP]
    omega

private theorem genislik_d9 (s : Nat) :
    genislik ([R, Q, R, Q, R] ++ tekrar s [Q, R, Q, R, Q, R]) = 14 + 18 * s := by
  rw [genislik_append, genislik_B9, genislik_tekrar_P9]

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

private theorem mem_tekrar_P9 {s : Nat} {a : Atom}
    (h : a ∈ tekrar s [Q, R, Q, R, Q, R]) : a = Q ∨ a = R := by
  induction s with
  | zero => simp [tekrar] at h
  | succ s ih =>
    simp only [tekrar, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (rfl | rfl | rfl | rfl | rfl | rfl) | htail
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact ih htail

private theorem mem_d9 {s : Nat} {a : Atom}
    (h : a ∈ [R, Q, R, Q, R] ++ tekrar s [Q, R, Q, R, Q, R]) : a = Q ∨ a = R := by
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (rfl | rfl | rfl | rfl | rfl) | htail
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact mem_tekrar_P9 htail

private theorem atom_w_eq_two_mul_kappa {a : Atom} {ka : Nat}
    (hQR : a = Q ∨ a = R) (hka : ka ∈ a.kappa) :
    a.w = 2 * ka := by
  rcases hQR with rfl | rfl
  · simp [Q] at hka; subst hka; rfl
  · simp [R] at hka; subst hka; rfl

private theorem split_B9 {pre post : List Atom} {a : Atom} {ka : Nat}
    (h : [R, Q, R, Q, R] = pre ++ a :: post) (hka : ka ∈ a.kappa) :
    (genislik pre + ka) % 3 = 1 := by
  cases pre with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at h
    rcases h with ⟨rfl, _⟩
    simp [genislik, R] at hka ⊢; omega
  | cons x1 r1 =>
    cases r1 with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      rcases h with ⟨rfl, rfl, _⟩
      simp [genislik, R, Q] at hka ⊢; omega
    | cons x2 r2 =>
      cases r2 with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, _⟩
        simp [genislik, R, Q] at hka ⊢; omega
      | cons x3 r3 =>
        cases r3 with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl, _⟩
          simp [genislik, R, Q] at hka ⊢; omega
        | cons x4 r4 =>
          cases r4 with
          | nil =>
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
            rcases h with ⟨rfl, rfl, rfl, rfl, rfl, _⟩
            simp [genislik, R, Q] at hka ⊢; omega
          | cons x5 r5 =>
            simp at h

private theorem split_P9_step {pre post : List Atom} {a : Atom} {ka : Nat}
    (h : [Q, R, Q, R, Q, R] = pre ++ a :: post) (hka : ka ∈ a.kappa) :
    (genislik pre + ka) % 3 = 2 := by
  cases pre with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at h
    rcases h with ⟨rfl, _⟩
    simp [genislik, Q] at hka ⊢; omega
  | cons x1 r1 =>
    cases r1 with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      rcases h with ⟨rfl, rfl, _⟩
      simp [genislik, Q, R] at hka ⊢; omega
    | cons x2 r2 =>
      cases r2 with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, _⟩
        simp [genislik, Q, R] at hka ⊢; omega
      | cons x3 r3 =>
        cases r3 with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl, _⟩
          simp [genislik, Q, R] at hka ⊢; omega
        | cons x4 r4 =>
          cases r4 with
          | nil =>
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
            rcases h with ⟨rfl, rfl, rfl, rfl, rfl, _⟩
            simp [genislik, Q, R] at hka ⊢; omega
          | cons x5 r5 =>
            cases r5 with
            | nil =>
              simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
              rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, _⟩
              simp [genislik, Q, R] at hka ⊢; omega
            | cons x6 r6 =>
              simp at h

private theorem split_tekrar_P9 {s : Nat} {pre post : List Atom} {a : Atom} {ka : Nat}
    (h : tekrar s [Q, R, Q, R, Q, R] = pre ++ a :: post) (hka : ka ∈ a.kappa) :
    (genislik pre + ka) % 3 = 2 := by
  induction s generalizing pre with
  | zero =>
    cases pre <;> simp [tekrar] at h
  | succ s ih =>
    simp only [tekrar] at h
    rcases append_eq_append_cons h with ⟨post1, h1, _⟩ | ⟨pre2, hpre, h2⟩
    · exact split_P9_step h1 hka
    · have ih2 := ih h2
      have hP : genislik [Q, R, Q, R, Q, R] = 18 := by simp [genislik, Q, R]
      rw [hpre, genislik_append, hP]
      omega

private theorem split_d9 {s : Nat} {pre post : List Atom} {a : Atom} {ka : Nat}
    (h : [R, Q, R, Q, R] ++ tekrar s [Q, R, Q, R, Q, R] = pre ++ a :: post)
    (hka : ka ∈ a.kappa) :
    (genislik pre + ka) % 3 = 1 ∧ (genislik post + ka) % 3 = 1 := by
  have hpre : (genislik pre + ka) % 3 = 1 := by
    rcases append_eq_append_cons h with ⟨post1, h1, _⟩ | ⟨pre2, hpre2, h2⟩
    · exact split_B9 h1 hka
    · have h2mod := split_tekrar_P9 h2 hka
      rw [hpre2, genislik_append, genislik_B9]
      omega
  have ha_mem : a ∈ [R, Q, R, Q, R] ++ tekrar s [Q, R, Q, R, Q, R] := by
    rw [h]; simp
  have haw : a.w = 2 * ka := atom_w_eq_two_mul_kappa (mem_d9 ha_mem) hka
  have htot : 14 + 18 * s = genislik pre + 2 * ka + genislik post := by
    calc 14 + 18 * s
        = genislik ([R, Q, R, Q, R] ++ tekrar s [Q, R, Q, R, Q, R]) := (genislik_d9 s).symm
      _ = genislik (pre ++ a :: post) := by rw [h]
      _ = genislik pre + 2 * ka + genislik post := by
          rw [genislik_append, genislik_cons, haw]; omega
  exact ⟨hpre, by omega⟩

/-- Sonuç 3.6 (k = 9): kap9a ⊗ R Q R Q R ((Q R)^3)^s ⊗ kap9b çizgesinde uzunluğu 9'a bölünen çevrim yok. -/
theorem K9 : Hedef_K9 := by
  intro s l huz
  rcases huz with h1 | h2 | h3 | h4 | h5 | h6 | h7
  · -- (1) Zincir içi çevrim
    rcases h1 with ⟨pre, a, mid, b, post, ka, kb, hd, hka, hkb, hlen⟩
    have hxa := (split_d9 hd hka).1
    have hd_b : [R, Q, R, Q, R] ++ tekrar s [Q, R, Q, R, Q, R] =
        (pre ++ a :: mid) ++ b :: post := by
      rw [hd, List.append_assoc, List.cons_append]
    have hxb := (split_d9 hd_b hkb).1
    have ha_mem : a ∈ [R, Q, R, Q, R] ++ tekrar s [Q, R, Q, R, Q, R] := by
      rw [hd]; simp
    have haw : a.w = 2 * ka := atom_w_eq_two_mul_kappa (mem_d9 ha_mem) hka
    have hmid : genislik (pre ++ a :: mid) = genislik pre + 2 * ka + genislik mid := by
      rw [genislik_append, genislik_cons, haw]
      omega
    omega
  · -- (2) Atomun kendi iç çevrimi
    rcases h2 with ⟨a, hamem, hic⟩
    rcases mem_d9 hamem with rfl | rfl
    · simp [Q] at hic; omega
    · simp [R] at hic
  · -- (3) Sol kapaktan a atomuna
    rcases h3 with ⟨pre, a, post, k, p, hd, hk, hp, hlen⟩
    have hpre := (split_d9 hd hk).1
    simp [kap9a] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> omega
  · -- (4) a atomundan sağ kapağa
    rcases h4 with ⟨pre, a, post, k, p, hd, hk, hp, hlen⟩
    have hpost := (split_d9 hd hk).2
    simp [kap9b] at hp
    rcases hp with rfl | rfl <;> omega
  · -- (5) İki kapak arasında tam geçiş
    rcases h5 with ⟨p, p', hp, hp', hlen⟩
    simp [kap9a, kap9b] at hp hp'
    rw [genislik_d9] at hlen
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> rcases hp' with rfl | rfl <;> omega
  · -- (6) Sol kapak iç çevrimi
    simp [kap9a] at h6
    rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · -- (7) Sağ kapak iç çevrimi
    simp [kap9b] at h7
    rcases h7 with rfl | rfl | rfl | rfl | rfl <;> omega

end KolL
