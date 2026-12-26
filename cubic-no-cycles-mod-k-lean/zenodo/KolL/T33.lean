import KolL.Ifade

namespace KolL

private def InX (q r : Nat) : Prop :=
  1 ≤ r ∧ r ≤ 4 * q + 1 ∧ (r % 4 = 0 ∨ r % 4 = 1)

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

private theorem genislik_periyot (q : Nat) :
    genislik (List.replicate (2 * q + 1) Q ++ [R]) = 2 * (4 * q + 3) := by
  rw [genislik_append, genislik_replicate_Q]
  simp [genislik_cons, genislik_nil, R]
  omega

private theorem genislik_tekrar (s : Nat) (p : List Atom) :
    genislik (tekrar s p) = s * genislik p := by
  induction s with
  | zero => simp [tekrar, genislik]
  | succ s ih =>
    simp [tekrar, genislik_append, ih, Nat.succ_mul]
    omega

private theorem genislik_d (q s : Nat) :
    genislik (R :: tekrar s (List.replicate (2 * q + 1) Q ++ [R])) =
      2 + s * (2 * (4 * q + 3)) := by
  rw [genislik_cons, genislik_tekrar, genislik_periyot]
  rfl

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

private theorem mem_tekrar_QR {q s : Nat} {a : Atom}
    (h : a ∈ tekrar s (List.replicate (2 * q + 1) Q ++ [R])) :
    a = Q ∨ a = R := by
  induction s with
  | zero => simp [tekrar] at h
  | succ s ih =>
    simp only [tekrar, List.mem_append, List.mem_replicate, List.mem_singleton] at h
    rcases h with (⟨_, rfl⟩ | rfl) | htail
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact ih htail

private theorem mem_d_QR {q s : Nat} {a : Atom}
    (h : a ∈ R :: tekrar s (List.replicate (2 * q + 1) Q ++ [R])) :
    a = Q ∨ a = R := by
  simp only [List.mem_cons] at h
  rcases h with rfl | htail
  · exact Or.inr rfl
  · exact mem_tekrar_QR htail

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

private theorem periyot_split {q : Nat} {pre post : List Atom} {a : Atom} {ka : Nat}
    (h : List.replicate (2 * q + 1) Q ++ [R] = pre ++ a :: post)
    (hka : ka ∈ a.kappa) :
    (∃ j, j < 2 * q + 1 ∧ genislik pre + ka = 4 * j + 2) ∨
    genislik pre + ka = 8 * q + 5 := by
  rcases append_eq_append_cons h with ⟨post1, h1, _⟩ | ⟨pre2, hpre, h2⟩
  · rcases replicate_Q_split h1 with ⟨rfl, j, hj, hgen⟩
    simp [Q] at hka
    subst hka
    exact Or.inl ⟨j, hj, by omega⟩
  · cases pre2 with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h2
      rcases h2 with ⟨rfl, _⟩
      simp [R] at hka
      subst hka
      rw [hpre, List.append_nil, genislik_replicate_Q]
      exact Or.inr (by omega)
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at h2
      cases ys <;> simp at h2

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

private theorem four_mul_mod_inX (q i : Nat) (h1 : 1 ≤ i) (h2 : i ≤ 2 * q + 1) :
    InX q ((4 * i) % (4 * q + 3)) := by
  if hi : i ≤ q then
    have hlt : 4 * i < 4 * q + 3 := by omega
    rw [Nat.mod_eq_of_lt hlt]
    exact ⟨by omega, by omega, Or.inl (by omega)⟩
  else
    have hge : 4 * q + 3 ≤ 4 * i := by omega
    have hlt2 : 4 * i < 2 * (4 * q + 3) := by omega
    rw [mod_of_lt_two_mul (4 * q + 3) (4 * i) hge hlt2]
    exact ⟨by omega, by omega, Or.inr (by omega)⟩

private theorem tekrar_split_center {q s : Nat} {pre post : List Atom} {a : Atom} {ka : Nat}
    (hq : 1 ≤ q)
    (h : tekrar s (List.replicate (2 * q + 1) Q ++ [R]) = pre ++ a :: post)
    (hka : ka ∈ a.kappa) :
    InX q ((2 + genislik pre + ka) % (4 * q + 3)) := by
  induction s generalizing pre with
  | zero =>
    cases pre <;> simp [tekrar] at h
  | succ s ih =>
    simp only [tekrar] at h
    rcases append_eq_append_cons h with ⟨post1, h1, _⟩ | ⟨pre2, hpre, h2⟩
    · rcases periyot_split h1 hka with ⟨j, hj, hsum⟩ | hsum
      · have hrew : 2 + genislik pre + ka = 4 * (j + 1) := by omega
        rw [hrew]
        exact four_mul_mod_inX q (j + 1) (by omega) (by omega)
      · have hrew : 2 + genislik pre + ka = 1 + (4 * q + 3) * 2 := by omega
        rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        exact ⟨by omega, by omega, Or.inr (by omega)⟩
    · have hgen : 2 + genislik pre + ka =
          (2 + genislik pre2 + ka) + (4 * q + 3) * 2 := by
        rw [hpre, genislik_append, genislik_periyot]
        omega
      rw [hgen, Nat.add_mul_mod_self_left]
      exact ih h2

private theorem d_split_center {q s : Nat} {pre post : List Atom} {a : Atom} {ka : Nat}
    (hq : 1 ≤ q)
    (h : R :: tekrar s (List.replicate (2 * q + 1) Q ++ [R]) = pre ++ a :: post)
    (hka : ka ∈ a.kappa) :
    InX q ((genislik pre + ka) % (4 * q + 3)) := by
  cases pre with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at h
    rcases h with ⟨rfl, _⟩
    simp [R] at hka
    subst hka
    rw [genislik_nil, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega, by omega, Or.inr (by omega)⟩
  | cons y ys =>
    simp only [List.cons_append, List.cons.injEq] at h
    rcases h with ⟨rfl, htail⟩
    rw [genislik_cons]
    simp only [R]
    exact tekrar_split_center hq htail hka

private theorem add_mod_eq_of_mod_zero (k x l : Nat) (hl : l % k = 0) :
    (x + l) % k = x % k := by
  rw [Nat.add_mod, hl, Nat.add_zero, Nat.mod_mod]

/-- Teorem 3.3: k = 4q + 3 ≥ 7. D ⊗ R (Q^{2q+1} R)^s ⊗ D çizgesinde uzunluğu k'ye bölünen çevrim yok. -/
theorem T33 : Hedef_T33 := by
  intro q s l hq huz hl
  rcases huz with h1 | h2 | h3 | h4 | h5 | h6 | h7
  · -- (1) Zincir içi çevrim
    rcases h1 with ⟨pre, a, mid, b, post, ka, kb, hd, hka, hkb, hlen⟩
    have hxa : InX q ((genislik pre + ka) % (4 * q + 3)) :=
      d_split_center hq hd hka
    have hd_b : R :: tekrar s (List.replicate (2 * q + 1) Q ++ [R]) =
        (pre ++ a :: mid) ++ b :: post := by
      rw [hd, List.append_assoc, List.cons_append]
    have hxb : InX q ((genislik (pre ++ a :: mid) + kb) % (4 * q + 3)) :=
      d_split_center hq hd_b hkb
    have ha_mem : a ∈ R :: tekrar s (List.replicate (2 * q + 1) Q ++ [R]) := by
      rw [hd]; simp
    have haw : a.w = 2 * ka := atom_w_eq_two_mul_kappa (mem_d_QR ha_mem) hka
    have heq : (genislik pre + ka) + l = (genislik (pre ++ a :: mid) + kb) + 2 := by
      rw [genislik_append, genislik_cons, haw, hlen]
      omega
    have h2mod : 2 % (4 * q + 3) = 2 := Nat.mod_eq_of_lt (by omega)
    have hmod : (genislik pre + ka) % (4 * q + 3) =
        ((genislik (pre ++ a :: mid) + kb) % (4 * q + 3) + 2) % (4 * q + 3) := by
      calc (genislik pre + ka) % (4 * q + 3)
          = ((genislik pre + ka) + l) % (4 * q + 3) :=
            (add_mod_eq_of_mod_zero (4 * q + 3) _ l hl).symm
        _ = ((genislik (pre ++ a :: mid) + kb) + 2) % (4 * q + 3) := by rw [heq]
        _ = ((genislik (pre ++ a :: mid) + kb) % (4 * q + 3) + 2 % (4 * q + 3)) % (4 * q + 3) :=
            Nat.add_mod _ _ _
        _ = ((genislik (pre ++ a :: mid) + kb) % (4 * q + 3) + 2) % (4 * q + 3) := by
            rw [h2mod]
    rcases hxa with ⟨hra1, hra2, hra4⟩
    rcases hxb with ⟨hrb1, hrb2, hrb4⟩
    if hrb_top : (genislik (pre ++ a :: mid) + kb) % (4 * q + 3) = 4 * q + 1 then
      have hzero : ((genislik (pre ++ a :: mid) + kb) % (4 * q + 3) + 2) % (4 * q + 3) = 0 := by
        rw [hrb_top]
        have : 4 * q + 1 + 2 = 4 * q + 3 := by omega
        rw [this, Nat.mod_self]
      omega
    else
      have hlt : (genislik (pre ++ a :: mid) + kb) % (4 * q + 3) + 2 < 4 * q + 3 := by omega
      rw [Nat.mod_eq_of_lt hlt] at hmod
      omega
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
    have hxa : InX q ((genislik pre + ka) % (4 * q + 3)) := d_split_center hq hd hka
    rcases hxa with ⟨hra1, hra2, hra4⟩
    simp [elmas] at hp
    have hp2mod : (p + 2) % (4 * q + 3) = p + 2 := Nat.mod_eq_of_lt (by omega)
    have hmod0 : (p + 2 + (genislik pre + ka) % (4 * q + 3)) % (4 * q + 3) = 0 := by
      have hrew : l = (p + 2) + (genislik pre + ka) := by omega
      rw [hrew, Nat.add_mod, hp2mod] at hl
      exact hl
    if hlt : p + 2 + (genislik pre + ka) % (4 * q + 3) < 4 * q + 3 then
      rw [Nat.mod_eq_of_lt hlt] at hmod0
      omega
    else
      have hle : 4 * q + 3 ≤ p + 2 + (genislik pre + ka) % (4 * q + 3) := by omega
      have hlt2 : p + 2 + (genislik pre + ka) % (4 * q + 3) < 2 * (4 * q + 3) := by omega
      rw [mod_of_lt_two_mul (4 * q + 3) _ hle hlt2] at hmod0
      rcases hp with rfl | rfl <;> omega
  · -- (4) a atomundan sağ kapağa
    rcases h4 with ⟨pre, a, post, ka, p, hd, hka, hp, hlen⟩
    have hxa : InX q ((genislik pre + ka) % (4 * q + 3)) := d_split_center hq hd hka
    rcases hxa with ⟨hra1, hra2, hra4⟩
    have ha_mem : a ∈ R :: tekrar s (List.replicate (2 * q + 1) Q ++ [R]) := by
      rw [hd]; simp
    have haw : a.w = 2 * ka := atom_w_eq_two_mul_kappa (mem_d_QR ha_mem) hka
    have heq : (genislik pre + ka) + l =
        p + 2 + genislik (R :: tekrar s (List.replicate (2 * q + 1) Q ++ [R])) := by
      have hgd : genislik (R :: tekrar s (List.replicate (2 * q + 1) Q ++ [R])) =
          genislik pre + a.w + genislik post := by
        rw [hd, genislik_append, genislik_cons]
        omega
      omega
    have hgd_mod : (p + 2 + genislik (R :: tekrar s (List.replicate (2 * q + 1) Q ++ [R]))) %
        (4 * q + 3) = (p + 4) % (4 * q + 3) := by
      have hgd_eq : p + 2 + genislik (R :: tekrar s (List.replicate (2 * q + 1) Q ++ [R])) =
          s * (2 * (4 * q + 3)) + (p + 4) := by
        rw [genislik_d]
        omega
      rw [hgd_eq, mod_add_two_mul_k]
    have hra_eq : (genislik pre + ka) % (4 * q + 3) = (p + 4) % (4 * q + 3) := by
      calc (genislik pre + ka) % (4 * q + 3)
          = ((genislik pre + ka) + l) % (4 * q + 3) :=
            (add_mod_eq_of_mod_zero (4 * q + 3) _ l hl).symm
        _ = (p + 2 + genislik (R :: tekrar s (List.replicate (2 * q + 1) Q ++ [R]))) %
            (4 * q + 3) := by rw [heq]
        _ = (p + 4) % (4 * q + 3) := hgd_mod
    simp [elmas] at hp
    rcases hp with rfl | rfl
    · have h6 : (2 + 4) % (4 * q + 3) = 6 := Nat.mod_eq_of_lt (by omega)
      rw [h6] at hra_eq
      omega
    · if hq1 : q = 1 then
        subst hq1
        simp at hra_eq
        omega
      else
        have h7 : (3 + 4) % (4 * q + 3) = 7 := Nat.mod_eq_of_lt (by omega)
        rw [h7] at hra_eq
        omega
  · -- (5) İki kapak arasında tam geçiş
    rcases h5 with ⟨p, p', hp, hp', hlen⟩
    simp [elmas] at hp hp'
    have hmod : l % (4 * q + 3) = (p + p' + 4) % (4 * q + 3) := by
      have heq : l = s * (2 * (4 * q + 3)) + (p + p' + 4) := by
        rw [hlen, genislik_d]
        omega
      rw [heq, mod_add_two_mul_k]
    rw [hmod] at hl
    if hq1 : q = 1 then
      subst hq1
      rcases hp with rfl | rfl <;> rcases hp' with rfl | rfl <;> omega
    else
      rw [Nat.mod_eq_of_lt (by omega)] at hl
      rcases hp with rfl | rfl <;> rcases hp' with rfl | rfl <;> omega
  · -- (6) Sol kapak iç çevrimi
    simp [elmas] at h6
    rcases h6 with rfl | rfl <;> rw [Nat.mod_eq_of_lt (by omega)] at hl <;> omega
  · -- (7) Sağ kapak iç çevrimi
    simp [elmas] at h7
    rcases h7 with rfl | rfl <;> rw [Nat.mod_eq_of_lt (by omega)] at hl <;> omega

end KolL
