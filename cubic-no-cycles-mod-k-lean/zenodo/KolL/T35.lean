import KolL.Ifade

namespace KolL

private def InX35 (q r : Nat) : Prop :=
  (1 ≤ r ∧ r ≤ 4 * q - 11 ∧ r % 4 = 1) ∨
  (2 ≤ r ∧ r ≤ 4 * q - 14 ∧ r % 4 = 2) ∨
  r = 4 * q - 8 ∨ r = 4 * q - 5 ∨ r = 4 * q - 2 ∨ r = 4 * q - 1

private theorem genislik_nil : genislik [] = 0 := rfl

private theorem genislik_cons (a : Atom) (l : List Atom) :
    genislik (a :: l) = a.w + genislik l := by
  simp [genislik]

private theorem genislik_append (l1 l2 : List Atom) :
    genislik (l1 ++ l2) = genislik l1 + genislik l2 := by
  induction l1 with
  | nil => simp [genislik]
  | cons a xs ih =>
    simp [genislik_cons, ih, Nat.add_assoc]

private theorem genislik_replicate_Q (n : Nat) :
    genislik (List.replicate n Q) = 4 * n := by
  induction n with
  | zero => simp [genislik]
  | succ n ih =>
    rw [List.replicate_succ, genislik_cons, ih]
    simp [Q]
    omega

private theorem genislik_B (q : Nat) (hq : 3 ≤ q) :
    genislik (List.replicate (q - 3) Q ++ [R, Q, R]) = 4 * q - 4 := by
  rw [genislik_append, genislik_replicate_Q]
  have hRQR : genislik [R, Q, R] = 8 := by simp [genislik, Q, R]
  rw [hRQR]
  omega

private theorem genislik_pi (q : Nat) (hq : 3 ≤ q) :
    genislik (List.replicate (q - 1) Q ++ [R] ++ List.replicate (q - 1) Q ++ [R, Q, R]) =
      2 * (4 * q + 1) := by
  rw [genislik_append, genislik_append, genislik_append, genislik_replicate_Q]
  have hR : genislik [R] = 2 := by simp [genislik, R]
  have hRQR : genislik [R, Q, R] = 8 := by simp [genislik, Q, R]
  rw [hR, hRQR]
  omega

private theorem genislik_tekrar (s : Nat) (p : List Atom) :
    genislik (tekrar s p) = s * genislik p := by
  induction s with
  | zero => simp [tekrar, genislik]
  | succ s ih =>
    simp [tekrar, genislik_append, ih, Nat.succ_mul]
    omega

private theorem genislik_d (q s : Nat) (hq : 3 ≤ q) :
    genislik (List.replicate (q - 3) Q ++ [R, Q, R] ++
      tekrar s (List.replicate (q - 1) Q ++ [R] ++ List.replicate (q - 1) Q ++ [R, Q, R])) =
      (4 * q - 4) + s * (2 * (4 * q + 1)) := by
  rw [genislik_append, genislik_B q hq, genislik_tekrar, genislik_pi q hq]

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

private theorem mem_tekrar_pi {q s : Nat} {a : Atom}
    (h : a ∈ tekrar s (List.replicate (q - 1) Q ++ [R] ++ List.replicate (q - 1) Q ++ [R, Q, R])) :
    a = Q ∨ a = R := by
  induction s with
  | zero => simp [tekrar] at h
  | succ s ih =>
    simp only [tekrar, List.mem_append, List.mem_replicate, List.mem_cons,
      List.not_mem_nil, or_false] at h
    rcases h with (((⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩) | (rfl | rfl | rfl)) | htail
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact ih htail

private theorem mem_d_QR {q s : Nat} {a : Atom}
    (h : a ∈ List.replicate (q - 3) Q ++ [R, Q, R] ++
      tekrar s (List.replicate (q - 1) Q ++ [R] ++ List.replicate (q - 1) Q ++ [R, Q, R])) :
    a = Q ∨ a = R := by
  simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (⟨_, rfl⟩ | (rfl | rfl | rfl)) | htail
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact mem_tekrar_pi htail

private theorem atom_w_eq_two_mul_kappa {a : Atom} {ka : Nat}
    (hQR : a = Q ∨ a = R) (hka : ka ∈ a.kappa) :
    a.w = 2 * ka := by
  rcases hQR with rfl | rfl
  · simp [Q] at hka; subst hka; rfl
  · simp [R] at hka; subst hka; rfl

private theorem replicate_Q_split {n : Nat} {pre post : List Atom} {a : Atom}
    (h : List.replicate n Q = pre ++ a :: post) :
    a = Q ∧ ∃ j, j < n ∧ genislik pre = 4 * j := by
  induction n generalizing pre with
  | zero =>
    cases pre <;> simp at h
  | succ n ih =>
    cases pre with
    | nil =>
      simp only [List.replicate_succ, List.nil_append, List.cons.injEq] at h
      exact ⟨h.1.symm, 0, Nat.zero_lt_succ n, rfl⟩
    | cons y ys =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h
      rcases h with ⟨hy, htail⟩
      rcases ih htail with ⟨ha, j, hj, hgen⟩
      refine ⟨ha, j + 1, Nat.succ_lt_succ hj, ?_⟩
      rw [genislik_cons, ← hy, hgen]
      simp [Q]
      omega

private theorem rqr_split {pre post : List Atom} {a : Atom} {ka : Nat}
    (h : [R, Q, R] = pre ++ a :: post) (hka : ka ∈ a.kappa) :
    genislik pre + ka = 1 ∨ genislik pre + ka = 4 ∨ genislik pre + ka = 7 := by
  cases pre with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at h
    rcases h with ⟨rfl, _⟩
    simp [R] at hka; subst hka
    exact Or.inl rfl
  | cons x xs =>
    cases xs with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      rcases h with ⟨rfl, rfl, _⟩
      simp [Q] at hka; subst hka
      exact Or.inr (Or.inl (by simp [genislik, R]))
    | cons y ys =>
      cases ys with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, _⟩
        simp [R] at hka; subst hka
        exact Or.inr (Or.inr (by simp [genislik, Q, R]))
      | cons z zs =>
        simp at h

private theorem mod_add_two_mul_k (k t x : Nat) :
    (t * (2 * k) + x) % k = x % k := by
  have h1 : t * (2 * k) + x = x + k * (2 * t) := by
    have hmul : t * (2 * k) = k * (2 * t) := by
      calc t * (2 * k) = (t * 2) * k := (Nat.mul_assoc t 2 k).symm
        _ = k * (t * 2) := Nat.mul_comm _ k
        _ = k * (2 * t) := by rw [Nat.mul_comm t 2]
    omega
  rw [h1, Nat.add_mul_mod_self_left]

private theorem mod_of_lt_two_mul (k n : Nat) (h1 : k ≤ n) (h2 : n < 2 * k) :
    n % k = n - k := by
  rw [Nat.mod_eq_sub_mod h1]
  exact Nat.mod_eq_of_lt (by omega)

private theorem B_split_center {q : Nat} {pre post : List Atom} {a : Atom} {ka : Nat}
    (hq : 3 ≤ q)
    (h : List.replicate (q - 3) Q ++ [R, Q, R] = pre ++ a :: post)
    (hka : ka ∈ a.kappa) :
    InX35 q ((genislik pre + ka) % (4 * q + 1)) := by
  rcases append_eq_append_cons h with ⟨post1, h1, _⟩ | ⟨pre2, hpre, h2⟩
  · rcases replicate_Q_split h1 with ⟨rfl, j, hj, hgen⟩
    simp [Q] at hka; subst hka
    rw [hgen, Nat.mod_eq_of_lt (by omega)]
    exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
  · rw [hpre, genislik_append, genislik_replicate_Q]
    rcases rqr_split h2 hka with hsum | hsum | hsum
    · have hrew : 4 * (q - 3) + genislik pre2 + ka = 4 * q - 11 := by omega
      rw [hrew, Nat.mod_eq_of_lt (by omega)]
      exact Or.inl ⟨by omega, by omega, by omega⟩
    · have hrew : 4 * (q - 3) + genislik pre2 + ka = 4 * q - 8 := by omega
      rw [hrew, Nat.mod_eq_of_lt (by omega)]
      exact Or.inr (Or.inr (Or.inl rfl))
    · have hrew : 4 * (q - 3) + genislik pre2 + ka = 4 * q - 5 := by omega
      rw [hrew, Nat.mod_eq_of_lt (by omega)]
      exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))

private theorem pi_split_center {q : Nat} {pre post : List Atom} {a : Atom} {ka : Nat}
    (hq : 3 ≤ q)
    (h : List.replicate (q - 1) Q ++ [R] ++ List.replicate (q - 1) Q ++ [R, Q, R] = pre ++ a :: post)
    (hka : ka ∈ a.kappa) :
    InX35 q (((4 * q - 4) + genislik pre + ka) % (4 * q + 1)) := by
  rcases append_eq_append_cons h with ⟨post1, h1, _⟩ | ⟨pre2, hpre, h2⟩
  · rcases append_eq_append_cons h1 with ⟨post2, h2a, _⟩ | ⟨pre3, hpre3, h2b⟩
    · rcases append_eq_append_cons h2a with ⟨post3, h3a, _⟩ | ⟨pre4, hpre4, h3b⟩
      · -- First Q^{q-1}
        rcases replicate_Q_split h3a with ⟨rfl, j, hj, hgen⟩
        simp [Q] at hka; subst hka
        if hj0 : j = 0 then
          have hrew : (4 * q - 4) + genislik pre + 2 = 4 * q - 2 := by omega
          rw [hrew, Nat.mod_eq_of_lt (by omega)]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        else
          have hge : 4 * q + 1 ≤ (4 * q - 4) + genislik pre + 2 := by omega
          have hlt2 : (4 * q - 4) + genislik pre + 2 < 2 * (4 * q + 1) := by omega
          rw [mod_of_lt_two_mul (4 * q + 1) _ hge hlt2]
          exact Or.inl ⟨by omega, by omega, by omega⟩
      · -- First R
        cases pre4 with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at h3b
          rcases h3b with ⟨rfl, _⟩
          simp [R] at hka; subst hka
          rw [hpre4, List.append_nil, genislik_replicate_Q]
          have hge : 4 * q + 1 ≤ (4 * q - 4) + 4 * (q - 1) + 1 := by omega
          have hlt2 : (4 * q - 4) + 4 * (q - 1) + 1 < 2 * (4 * q + 1) := by omega
          rw [mod_of_lt_two_mul (4 * q + 1) _ hge hlt2]
          have hval : (4 * q - 4) + 4 * (q - 1) + 1 - (4 * q + 1) = 4 * q - 8 := by omega
          rw [hval]
          exact Or.inr (Or.inr (Or.inl rfl))
        | cons x xs =>
          simp only [List.cons_append, List.cons.injEq] at h3b
          cases xs <;> simp at h3b
    · -- Second Q^{q-1}
      rcases replicate_Q_split h2b with ⟨rfl, j, hj, hgen⟩
      simp [Q] at hka; subst hka
      rw [hpre3, genislik_append, genislik_append, genislik_replicate_Q, hgen]
      have hR : genislik [R] = 2 := by simp [genislik, R]
      rw [hR]
      if hj0 : j = 0 then
        have hrew : (4 * q - 4) + (4 * (q - 1) + 2 + 4 * j) + 2 =
            (4 * q - 5) + (4 * q + 1) * 1 := by omega
        rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      else if hj1 : j = 1 then
        have hrew : (4 * q - 4) + (4 * (q - 1) + 2 + 4 * j) + 2 =
            (4 * q - 1) + (4 * q + 1) * 1 := by omega
        rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      else
        have hrew : (4 * q - 4) + (4 * (q - 1) + 2 + 4 * j) + 2 =
            (4 * j - 6) + (4 * q + 1) * 2 := by omega
        rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
  · -- Trailing [R, Q, R]
    rw [hpre, genislik_append, genislik_append, genislik_append, genislik_replicate_Q]
    have hR : genislik [R] = 2 := by simp [genislik, R]
    rw [hR]
    rcases rqr_split h2 hka with hsum | hsum | hsum
    · have hrew : (4 * q - 4) + (4 * (q - 1) + 2 + 4 * (q - 1) + genislik pre2) + ka =
          (4 * q - 11) + (4 * q + 1) * 2 := by omega
      rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      exact Or.inl ⟨by omega, by omega, by omega⟩
    · have hrew : (4 * q - 4) + (4 * (q - 1) + 2 + 4 * (q - 1) + genislik pre2) + ka =
          (4 * q - 8) + (4 * q + 1) * 2 := by omega
      rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      exact Or.inr (Or.inr (Or.inl rfl))
    · have hrew : (4 * q - 4) + (4 * (q - 1) + 2 + 4 * (q - 1) + genislik pre2) + ka =
          (4 * q - 5) + (4 * q + 1) * 2 := by omega
      rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))

private theorem tekrar_pi_split_center {q s : Nat} {pre post : List Atom} {a : Atom} {ka : Nat}
    (hq : 3 ≤ q)
    (h : tekrar s (List.replicate (q - 1) Q ++ [R] ++ List.replicate (q - 1) Q ++ [R, Q, R]) =
      pre ++ a :: post)
    (hka : ka ∈ a.kappa) :
    InX35 q (((4 * q - 4) + genislik pre + ka) % (4 * q + 1)) := by
  induction s generalizing pre with
  | zero =>
    cases pre <;> simp [tekrar] at h
  | succ s ih =>
    simp only [tekrar] at h
    rcases append_eq_append_cons h with ⟨post1, h1, _⟩ | ⟨pre2, hpre, h2⟩
    · exact pi_split_center hq h1 hka
    · have hgen : (4 * q - 4) + genislik pre + ka =
          ((4 * q - 4) + genislik pre2 + ka) + (4 * q + 1) * 2 := by
        rw [hpre, genislik_append, genislik_pi q hq]
        omega
      rw [hgen, Nat.add_mul_mod_self_left]
      exact ih h2

private theorem d_split_center {q s : Nat} {pre post : List Atom} {a : Atom} {ka : Nat}
    (hq : 3 ≤ q)
    (h : List.replicate (q - 3) Q ++ [R, Q, R] ++
      tekrar s (List.replicate (q - 1) Q ++ [R] ++ List.replicate (q - 1) Q ++ [R, Q, R]) =
      pre ++ a :: post)
    (hka : ka ∈ a.kappa) :
    InX35 q ((genislik pre + ka) % (4 * q + 1)) := by
  rcases append_eq_append_cons h with ⟨post1, h1, _⟩ | ⟨pre2, hpre, h2⟩
  · exact B_split_center hq h1 hka
  · rw [hpre, genislik_append, genislik_B q hq]
    exact tekrar_pi_split_center hq h2 hka

private theorem add_mod_eq_of_mod_zero (k x l : Nat) (hl : l % k = 0) :
    (x + l) % k = x % k := by
  rw [Nat.add_mod, hl, Nat.add_zero, Nat.mod_mod]

private theorem not_inX35_add_two {q ra rb : Nat} (hq : 3 ≤ q)
    (ha : InX35 q ra) (hb : InX35 q rb)
    (hmod : ra = (rb + 2) % (4 * q + 1)) : False := by
  rcases hb with ⟨h1, h2, h4⟩ | ⟨h1, h2, h4⟩ | rfl | rfl | rfl | rfl
  · rw [Nat.mod_eq_of_lt (by omega)] at hmod
    rcases ha with ⟨_, _, _⟩ | ⟨_, _, _⟩ | rfl | rfl | rfl | rfl <;> omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hmod
    rcases ha with ⟨_, _, _⟩ | ⟨_, _, _⟩ | rfl | rfl | rfl | rfl <;> omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hmod
    rcases ha with ⟨_, _, _⟩ | ⟨_, _, _⟩ | rfl | rfl | rfl | rfl <;> omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hmod
    rcases ha with ⟨_, _, _⟩ | ⟨_, _, _⟩ | rfl | rfl | rfl | rfl <;> omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hmod
    rcases ha with ⟨_, _, _⟩ | ⟨_, _, _⟩ | rfl | rfl | rfl | rfl <;> omega
  · have hzero : (4 * q - 1 + 2) % (4 * q + 1) = 0 := by
      have : 4 * q - 1 + 2 = 4 * q + 1 := by omega
      rw [this, Nat.mod_self]
    rw [hzero] at hmod
    rcases ha with ⟨_, _, _⟩ | ⟨_, _, _⟩ | rfl | rfl | rfl | rfl <;> omega

/-- Teorem 3.5: k = 4q + 1 ≥ 13, π = Q^{q−1} R Q^{q−1} R Q R. D ⊗ Q^{q−3} R Q R π^s ⊗ D çizgesinde
    uzunluğu k'ye bölünen çevrim yok. -/
theorem T35 : Hedef_T35 := by
  intro q s l hq huz hl
  rcases huz with h1 | h2 | h3 | h4 | h5 | h6 | h7
  · -- (1) Zincir içi çevrim
    rcases h1 with ⟨pre, a, mid, b, post, ka, kb, hd, hka, hkb, hlen⟩
    have hxa := d_split_center hq hd hka
    have hd_b : List.replicate (q - 3) Q ++ [R, Q, R] ++
        tekrar s (List.replicate (q - 1) Q ++ [R] ++ List.replicate (q - 1) Q ++ [R, Q, R]) =
        (pre ++ a :: mid) ++ b :: post := by
      rw [hd, List.append_assoc, List.cons_append]
    have hxb := d_split_center hq hd_b hkb
    have ha_mem : a ∈ List.replicate (q - 3) Q ++ [R, Q, R] ++
        tekrar s (List.replicate (q - 1) Q ++ [R] ++ List.replicate (q - 1) Q ++ [R, Q, R]) := by
      rw [hd]; simp
    have haw : a.w = 2 * ka := atom_w_eq_two_mul_kappa (mem_d_QR ha_mem) hka
    have heq : (genislik pre + ka) + l = (genislik (pre ++ a :: mid) + kb) + 2 := by
      rw [genislik_append, genislik_cons, haw, hlen]
      omega
    have h2mod : 2 % (4 * q + 1) = 2 := Nat.mod_eq_of_lt (by omega)
    have hmod : (genislik pre + ka) % (4 * q + 1) =
        ((genislik (pre ++ a :: mid) + kb) % (4 * q + 1) + 2) % (4 * q + 1) := by
      calc (genislik pre + ka) % (4 * q + 1)
          = ((genislik pre + ka) + l) % (4 * q + 1) :=
            (add_mod_eq_of_mod_zero (4 * q + 1) _ l hl).symm
        _ = ((genislik (pre ++ a :: mid) + kb) + 2) % (4 * q + 1) := by rw [heq]
        _ = ((genislik (pre ++ a :: mid) + kb) % (4 * q + 1) + 2 % (4 * q + 1)) % (4 * q + 1) :=
            Nat.add_mod _ _ _
        _ = ((genislik (pre ++ a :: mid) + kb) % (4 * q + 1) + 2) % (4 * q + 1) := by
            rw [h2mod]
    exact not_inX35_add_two hq hxa hxb hmod
  · -- (2) Atomun kendi iç çevrimi
    rcases h2 with ⟨a, hamem, hic⟩
    rcases mem_d_QR hamem with rfl | rfl
    · simp [Q] at hic
      subst hic
      rw [Nat.mod_eq_of_lt (by omega)] at hl
      omega
    · simp [R] at hic
  · -- (3) Sol kapaktan a atomuna
    rcases h3 with ⟨pre, a, post, ka, p, hd, hka, hp, hlen⟩
    have hxa := d_split_center hq hd hka
    simp [elmas] at hp
    have hp2mod : (p + 2) % (4 * q + 1) = p + 2 := Nat.mod_eq_of_lt (by omega)
    have hmod0 : (p + 2 + (genislik pre + ka) % (4 * q + 1)) % (4 * q + 1) = 0 := by
      have hrew : l = (p + 2) + (genislik pre + ka) := by omega
      rw [hrew, Nat.add_mod, hp2mod] at hl
      exact hl
    have hra_bounds : 1 ≤ (genislik pre + ka) % (4 * q + 1) ∧
        (genislik pre + ka) % (4 * q + 1) ≤ 4 * q - 1 := by
      rcases hxa with ⟨_, _, _⟩ | ⟨_, _, _⟩ | h | h | h | h <;> omega
    if hlt : p + 2 + (genislik pre + ka) % (4 * q + 1) < 4 * q + 1 then
      rw [Nat.mod_eq_of_lt hlt] at hmod0
      omega
    else
      have hle : 4 * q + 1 ≤ p + 2 + (genislik pre + ka) % (4 * q + 1) := by omega
      have hlt2 : p + 2 + (genislik pre + ka) % (4 * q + 1) < 2 * (4 * q + 1) := by omega
      rw [mod_of_lt_two_mul (4 * q + 1) _ hle hlt2] at hmod0
      rcases hp with rfl | rfl <;>
        rcases hxa with ⟨_, _, _⟩ | ⟨_, _, _⟩ | h | h | h | h <;> omega
  · -- (4) a atomundan sağ kapağa
    rcases h4 with ⟨pre, a, post, ka, p, hd, hka, hp, hlen⟩
    have hxa := d_split_center hq hd hka
    have ha_mem : a ∈ List.replicate (q - 3) Q ++ [R, Q, R] ++
        tekrar s (List.replicate (q - 1) Q ++ [R] ++ List.replicate (q - 1) Q ++ [R, Q, R]) := by
      rw [hd]; simp
    have haw : a.w = 2 * ka := atom_w_eq_two_mul_kappa (mem_d_QR ha_mem) hka
    have heq : (genislik pre + ka) + l =
        p + 2 + genislik (List.replicate (q - 3) Q ++ [R, Q, R] ++
          tekrar s (List.replicate (q - 1) Q ++ [R] ++ List.replicate (q - 1) Q ++ [R, Q, R])) := by
      have hgd : genislik (List.replicate (q - 3) Q ++ [R, Q, R] ++
          tekrar s (List.replicate (q - 1) Q ++ [R] ++ List.replicate (q - 1) Q ++ [R, Q, R])) =
          genislik pre + a.w + genislik post := by
        rw [hd, genislik_append, genislik_cons]
        omega
      omega
    have hgd_mod : (p + 2 + genislik (List.replicate (q - 3) Q ++ [R, Q, R] ++
        tekrar s (List.replicate (q - 1) Q ++ [R] ++ List.replicate (q - 1) Q ++ [R, Q, R]))) %
        (4 * q + 1) = (p + 4 * q - 2) % (4 * q + 1) := by
      have hgd_eq : p + 2 + genislik (List.replicate (q - 3) Q ++ [R, Q, R] ++
          tekrar s (List.replicate (q - 1) Q ++ [R] ++ List.replicate (q - 1) Q ++ [R, Q, R])) =
          s * (2 * (4 * q + 1)) + (p + 4 * q - 2) := by
        rw [genislik_d q s hq]
        omega
      rw [hgd_eq, mod_add_two_mul_k]
    have hra_eq : (genislik pre + ka) % (4 * q + 1) = (p + 4 * q - 2) % (4 * q + 1) := by
      calc (genislik pre + ka) % (4 * q + 1)
          = ((genislik pre + ka) + l) % (4 * q + 1) :=
            (add_mod_eq_of_mod_zero (4 * q + 1) _ l hl).symm
        _ = (p + 2 + genislik (List.replicate (q - 3) Q ++ [R, Q, R] ++
            tekrar s (List.replicate (q - 1) Q ++ [R] ++ List.replicate (q - 1) Q ++ [R, Q, R]))) %
            (4 * q + 1) := by rw [heq]
        _ = (p + 4 * q - 2) % (4 * q + 1) := hgd_mod
    simp [elmas] at hp
    rcases hp with rfl | rfl
    · have h4q : (2 + 4 * q - 2) % (4 * q + 1) = 4 * q := by
        have : 2 + 4 * q - 2 = 4 * q := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      rw [h4q] at hra_eq
      rcases hxa with ⟨_, _, _⟩ | ⟨_, _, _⟩ | h | h | h | h <;> omega
    · have h0 : (3 + 4 * q - 2) % (4 * q + 1) = 0 := by
        have : 3 + 4 * q - 2 = 4 * q + 1 := by omega
        rw [this, Nat.mod_self]
      rw [h0] at hra_eq
      rcases hxa with ⟨_, _, _⟩ | ⟨_, _, _⟩ | h | h | h | h <;> omega
  · -- (5) İki kapak arasında tam geçiş
    rcases h5 with ⟨p, p', hp, hp', hlen⟩
    simp [elmas] at hp hp'
    have hmod : l % (4 * q + 1) = (p + p' + 4 * q - 2) % (4 * q + 1) := by
      have heq : l = s * (2 * (4 * q + 1)) + (p + p' + 4 * q - 2) := by
        rw [hlen, genislik_d q s hq]
        omega
      rw [heq, mod_add_two_mul_k]
    rw [hmod] at hl
    have hge : 4 * q + 1 ≤ p + p' + 4 * q - 2 := by omega
    have hlt2 : p + p' + 4 * q - 2 < 2 * (4 * q + 1) := by omega
    rw [mod_of_lt_two_mul (4 * q + 1) _ hge hlt2] at hl
    omega
  · -- (6) Sol kapak iç çevrimi
    simp [elmas] at h6
    rcases h6 with rfl | rfl <;> rw [Nat.mod_eq_of_lt (by omega)] at hl <;> omega
  · -- (7) Sağ kapak iç çevrimi
    simp [elmas] at h7
    rcases h7 with rfl | rfl <;> rw [Nat.mod_eq_of_lt (by omega)] at hl <;> omega

end KolL
