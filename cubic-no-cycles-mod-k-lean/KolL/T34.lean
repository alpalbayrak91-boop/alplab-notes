import KolL.Ifade

namespace KolL

private def InX34 (a r : Nat) : Prop :=
  r = 1 ∨ (4 ≤ r ∧ r ≤ 4 * a ∧ r % 4 = 0)

private theorem genislik_nil : genislik [] = 0 := rfl

private theorem genislik_cons (x : Atom) (l : List Atom) :
    genislik (x :: l) = x.w + genislik l := by
  simp [genislik]

private theorem genislik_append (l1 l2 : List Atom) :
    genislik (l1 ++ l2) = genislik l1 + genislik l2 := by
  induction l1 with
  | nil => simp [genislik]
  | cons x xs ih =>
    simp [genislik_cons, ih, Nat.add_assoc]

private theorem genislik_replicate_Q (n : Nat) :
    genislik (List.replicate n Q) = 4 * n := by
  induction n with
  | zero => simp [genislik]
  | succ n ih =>
    rw [List.replicate_succ, genislik_cons, ih]
    simp [Q]
    omega

private theorem genislik_periyot (a : Nat) :
    genislik (List.replicate a Q ++ [R]) = 4 * a + 2 := by
  rw [genislik_append, genislik_replicate_Q]
  simp [genislik_cons, genislik_nil, R]

private theorem genislik_tekrar (s : Nat) (p : List Atom) :
    genislik (tekrar s p) = s * genislik p := by
  induction s with
  | zero => simp [tekrar, genislik]
  | succ s ih =>
    simp [tekrar, genislik_append, ih, Nat.succ_mul]
    omega

private theorem genislik_d (a s : Nat) :
    genislik (R :: tekrar s (List.replicate a Q ++ [R])) =
      2 + s * (4 * a + 2) := by
  rw [genislik_cons, genislik_tekrar, genislik_periyot]
  rfl

private theorem append_eq_append_cons {α : Type} {l1 l2 pre post : List α} {x : α}
    (h : l1 ++ l2 = pre ++ x :: post) :
    (∃ post1, l1 = pre ++ x :: post1 ∧ post = post1 ++ l2) ∨
    (∃ pre2, pre = l1 ++ pre2 ∧ l2 = pre2 ++ x :: post) := by
  induction l1 generalizing pre with
  | nil =>
    exact Or.inr ⟨pre, rfl, h⟩
  | cons y ys ih =>
    cases pre with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact Or.inl ⟨ys, rfl, rfl⟩
    | cons z zs =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, htail⟩
      rcases ih htail with ⟨post1, h1, h2⟩ | ⟨pre2, h1, h2⟩
      · exact Or.inl ⟨post1, by rw [h1]; rfl, h2⟩
      · exact Or.inr ⟨pre2, by rw [h1]; rfl, h2⟩

private theorem mem_tekrar_QR {a s : Nat} {x : Atom}
    (h : x ∈ tekrar s (List.replicate a Q ++ [R])) :
    x = Q ∨ x = R := by
  induction s with
  | zero => simp [tekrar] at h
  | succ s ih =>
    simp only [tekrar, List.mem_append, List.mem_replicate, List.mem_singleton] at h
    rcases h with (⟨_, rfl⟩ | rfl) | htail
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact ih htail

private theorem mem_d_QR {a s : Nat} {x : Atom}
    (h : x ∈ R :: tekrar s (List.replicate a Q ++ [R])) :
    x = Q ∨ x = R := by
  simp only [List.mem_cons] at h
  rcases h with rfl | htail
  · exact Or.inr rfl
  · exact mem_tekrar_QR htail

private theorem atom_w_eq_two_mul_kappa {x : Atom} {kx : Nat}
    (hQR : x = Q ∨ x = R) (hkx : kx ∈ x.kappa) :
    x.w = 2 * kx := by
  rcases hQR with rfl | rfl
  · simp [Q] at hkx; subst hkx; rfl
  · simp [R] at hkx; subst hkx; rfl

private theorem replicate_Q_split {n : Nat} {pre post : List Atom} {x : Atom}
    (h : List.replicate n Q = pre ++ x :: post) :
    x = Q ∧ ∃ j, j < n ∧ genislik pre = 4 * j := by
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
      rcases ih htail with ⟨hx, j, hj, hgen⟩
      refine ⟨hx, j + 1, Nat.succ_lt_succ hj, ?_⟩
      rw [genislik_cons, ← hy, hgen]
      simp [Q]
      omega

private theorem periyot_split {a : Nat} {pre post : List Atom} {x : Atom} {kx : Nat}
    (h : List.replicate a Q ++ [R] = pre ++ x :: post)
    (hkx : kx ∈ x.kappa) :
    (∃ j, j < a ∧ genislik pre + kx = 4 * j + 2) ∨
    genislik pre + kx = 4 * a + 1 := by
  rcases append_eq_append_cons h with ⟨post1, h1, _⟩ | ⟨pre2, hpre, h2⟩
  · rcases replicate_Q_split h1 with ⟨rfl, j, hj, hgen⟩
    simp [Q] at hkx
    subst hkx
    exact Or.inl ⟨j, hj, by omega⟩
  · cases pre2 with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h2
      rcases h2 with ⟨rfl, _⟩
      simp [R] at hkx
      subst hkx
      rw [hpre, List.append_nil, genislik_replicate_Q]
      exact Or.inr (by omega)
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at h2
      cases ys <;> simp at h2

private theorem mod_add_mul_k (k t x : Nat) :
    (t * k + x) % k = x % k := by
  have h1 : t * k + x = x + k * t := by
    rw [Nat.mul_comm t k, Nat.add_comm]
  rw [h1, Nat.add_mul_mod_self_left]

private theorem mod_of_lt_two_mul (k n : Nat) (h1 : k ≤ n) (h2 : n < 2 * k) :
    n % k = n - k := by
  rw [Nat.mod_eq_sub_mod h1]
  exact Nat.mod_eq_of_lt (by omega)

private theorem tekrar_split_center {a s : Nat} {pre post : List Atom} {x : Atom} {kx : Nat}
    (ha : 3 ≤ a)
    (h : tekrar s (List.replicate a Q ++ [R]) = pre ++ x :: post)
    (hkx : kx ∈ x.kappa) :
    InX34 a ((2 + genislik pre + kx) % (4 * a + 2)) := by
  induction s generalizing pre with
  | zero =>
    cases pre <;> simp [tekrar] at h
  | succ s ih =>
    simp only [tekrar] at h
    rcases append_eq_append_cons h with ⟨post1, h1, _⟩ | ⟨pre2, hpre, h2⟩
    · rcases periyot_split h1 hkx with ⟨j, hj, hsum⟩ | hsum
      · have hrew : 2 + genislik pre + kx = 4 * (j + 1) := by omega
        rw [hrew, Nat.mod_eq_of_lt (by omega)]
        exact Or.inr ⟨by omega, by omega, by omega⟩
      · have hrew : 2 + genislik pre + kx = 1 + (4 * a + 2) * 1 := by omega
        rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        exact Or.inl rfl
    · have hgen : 2 + genislik pre + kx =
          (2 + genislik pre2 + kx) + (4 * a + 2) * 1 := by
        rw [hpre, genislik_append, genislik_periyot]
        omega
      rw [hgen, Nat.add_mul_mod_self_left]
      exact ih h2

private theorem d_split_center {a s : Nat} {pre post : List Atom} {x : Atom} {kx : Nat}
    (ha : 3 ≤ a)
    (h : R :: tekrar s (List.replicate a Q ++ [R]) = pre ++ x :: post)
    (hkx : kx ∈ x.kappa) :
    InX34 a ((genislik pre + kx) % (4 * a + 2)) := by
  cases pre with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at h
    rcases h with ⟨rfl, _⟩
    simp [R] at hkx
    subst hkx
    rw [genislik_nil, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    exact Or.inl rfl
  | cons y ys =>
    simp only [List.cons_append, List.cons.injEq] at h
    rcases h with ⟨rfl, htail⟩
    rw [genislik_cons]
    simp only [R]
    exact tekrar_split_center ha htail hkx

private theorem add_mod_eq_of_mod_zero (k x l : Nat) (hl : l % k = 0) :
    (x + l) % k = x % k := by
  rw [Nat.add_mod, hl, Nat.add_zero, Nat.mod_mod]

/-- Teorem 3.4: k = 4a + 2 ≥ 14. D ⊗ R (Q^a R)^s ⊗ D çizgesinde uzunluğu k'ye bölünen çevrim yok. -/
theorem T34 : Hedef_T34 := by
  intro a s l ha huz hl
  rcases huz with h1 | h2 | h3 | h4 | h5 | h6 | h7
  · -- (1) Zincir içi çevrim
    rcases h1 with ⟨pre, x, mid, y, post, kx, ky, hd, hkx, hky, hlen⟩
    have hxa : InX34 a ((genislik pre + kx) % (4 * a + 2)) :=
      d_split_center ha hd hkx
    have hd_y : R :: tekrar s (List.replicate a Q ++ [R]) =
        (pre ++ x :: mid) ++ y :: post := by
      rw [hd, List.append_assoc, List.cons_append]
    have hxb : InX34 a ((genislik (pre ++ x :: mid) + ky) % (4 * a + 2)) :=
      d_split_center ha hd_y hky
    have hx_mem : x ∈ R :: tekrar s (List.replicate a Q ++ [R]) := by
      rw [hd]; simp
    have hxw : x.w = 2 * kx := atom_w_eq_two_mul_kappa (mem_d_QR hx_mem) hkx
    have heq : (genislik pre + kx) + l = (genislik (pre ++ x :: mid) + ky) + 2 := by
      rw [genislik_append, genislik_cons, hxw, hlen]
      omega
    have h2mod : 2 % (4 * a + 2) = 2 := Nat.mod_eq_of_lt (by omega)
    have hmod : (genislik pre + kx) % (4 * a + 2) =
        ((genislik (pre ++ x :: mid) + ky) % (4 * a + 2) + 2) % (4 * a + 2) := by
      calc (genislik pre + kx) % (4 * a + 2)
          = ((genislik pre + kx) + l) % (4 * a + 2) :=
            (add_mod_eq_of_mod_zero (4 * a + 2) _ l hl).symm
        _ = ((genislik (pre ++ x :: mid) + ky) + 2) % (4 * a + 2) := by rw [heq]
        _ = ((genislik (pre ++ x :: mid) + ky) % (4 * a + 2) + 2 % (4 * a + 2)) % (4 * a + 2) :=
            Nat.add_mod _ _ _
        _ = ((genislik (pre ++ x :: mid) + ky) % (4 * a + 2) + 2) % (4 * a + 2) := by
            rw [h2mod]
    rcases hxb with hrb1 | ⟨hrb_lo, hrb_hi, hrb4⟩
    · rw [hrb1] at hmod
      have h3 : (1 + 2) % (4 * a + 2) = 3 := Nat.mod_eq_of_lt (by omega)
      rw [h3] at hmod
      rcases hxa with hra1 | ⟨_, _, hra4⟩ <;> omega
    · if hrb_top : (genislik (pre ++ x :: mid) + ky) % (4 * a + 2) = 4 * a then
        rw [hrb_top] at hmod
        have hzero : (4 * a + 2) % (4 * a + 2) = 0 := Nat.mod_self _
        rw [hzero] at hmod
        rcases hxa with hra1 | ⟨hra_lo, _, _⟩ <;> omega
      else
        have hlt : (genislik (pre ++ x :: mid) + ky) % (4 * a + 2) + 2 < 4 * a + 2 := by omega
        rw [Nat.mod_eq_of_lt hlt] at hmod
        rcases hxa with hra1 | ⟨_, _, hra4⟩ <;> omega
  · -- (2) Atomun kendi iç çevrimi
    rcases h2 with ⟨x, hxmem, hic⟩
    rcases mem_d_QR hxmem with rfl | rfl
    · simp [Q] at hic
      subst hic
      rw [Nat.mod_eq_of_lt (by omega)] at hl
      omega
    · simp [R] at hic
  · -- (3) Sol kapaktan x atomuna
    rcases h3 with ⟨pre, x, post, kx, p, hd, hkx, hp, hlen⟩
    have hxa : InX34 a ((genislik pre + kx) % (4 * a + 2)) := d_split_center ha hd hkx
    simp [elmas] at hp
    have hp2mod : (p + 2) % (4 * a + 2) = p + 2 := Nat.mod_eq_of_lt (by omega)
    have hmod0 : (p + 2 + (genislik pre + kx) % (4 * a + 2)) % (4 * a + 2) = 0 := by
      have hrew : l = (p + 2) + (genislik pre + kx) := by omega
      rw [hrew, Nat.add_mod, hp2mod] at hl
      exact hl
    rcases hxa with hra1 | ⟨hra_lo, hra_hi, hra4⟩
    · rw [hra1] at hmod0
      rw [Nat.mod_eq_of_lt (by omega)] at hmod0
      omega
    · if hlt : p + 2 + (genislik pre + kx) % (4 * a + 2) < 4 * a + 2 then
        rw [Nat.mod_eq_of_lt hlt] at hmod0
        omega
      else
        have hle : 4 * a + 2 ≤ p + 2 + (genislik pre + kx) % (4 * a + 2) := by omega
        have hlt2 : p + 2 + (genislik pre + kx) % (4 * a + 2) < 2 * (4 * a + 2) := by omega
        rw [mod_of_lt_two_mul (4 * a + 2) _ hle hlt2] at hmod0
        rcases hp with rfl | rfl <;> omega
  · -- (4) x atomundan sağ kapağa
    rcases h4 with ⟨pre, x, post, kx, p, hd, hkx, hp, hlen⟩
    have hxa : InX34 a ((genislik pre + kx) % (4 * a + 2)) := d_split_center ha hd hkx
    have hx_mem : x ∈ R :: tekrar s (List.replicate a Q ++ [R]) := by
      rw [hd]; simp
    have hxw : x.w = 2 * kx := atom_w_eq_two_mul_kappa (mem_d_QR hx_mem) hkx
    have heq : (genislik pre + kx) + l =
        p + 2 + genislik (R :: tekrar s (List.replicate a Q ++ [R])) := by
      have hgd : genislik (R :: tekrar s (List.replicate a Q ++ [R])) =
          genislik pre + x.w + genislik post := by
        rw [hd, genislik_append, genislik_cons]
        omega
      omega
    have hgd_mod : (p + 2 + genislik (R :: tekrar s (List.replicate a Q ++ [R]))) %
        (4 * a + 2) = (p + 4) % (4 * a + 2) := by
      have hgd_eq : p + 2 + genislik (R :: tekrar s (List.replicate a Q ++ [R])) =
          s * (4 * a + 2) + (p + 4) := by
        rw [genislik_d]
        omega
      rw [hgd_eq, mod_add_mul_k]
    have hra_eq : (genislik pre + kx) % (4 * a + 2) = (p + 4) % (4 * a + 2) := by
      calc (genislik pre + kx) % (4 * a + 2)
          = ((genislik pre + kx) + l) % (4 * a + 2) :=
            (add_mod_eq_of_mod_zero (4 * a + 2) _ l hl).symm
        _ = (p + 2 + genislik (R :: tekrar s (List.replicate a Q ++ [R]))) %
            (4 * a + 2) := by rw [heq]
        _ = (p + 4) % (4 * a + 2) := hgd_mod
    simp [elmas] at hp
    have hp4 : (p + 4) % (4 * a + 2) = p + 4 := Nat.mod_eq_of_lt (by omega)
    rw [hp4] at hra_eq
    rcases hxa with hra1 | ⟨_, _, hra4⟩ <;> rcases hp with rfl | rfl <;> omega
  · -- (5) İki kapak arasında tam geçiş
    rcases h5 with ⟨p, p', hp, hp', hlen⟩
    simp [elmas] at hp hp'
    have hmod : l % (4 * a + 2) = (p + p' + 4) % (4 * a + 2) := by
      have heq : l = s * (4 * a + 2) + (p + p' + 4) := by
        rw [hlen, genislik_d]
        omega
      rw [heq, mod_add_mul_k]
    rw [hmod, Nat.mod_eq_of_lt (by omega)] at hl
    omega
  · -- (6) Sol kapak iç çevrimi
    simp [elmas] at h6
    rcases h6 with rfl | rfl <;> rw [Nat.mod_eq_of_lt (by omega)] at hl <;> omega
  · -- (7) Sağ kapak iç çevrimi
    simp [elmas] at h7
    rcases h7 with rfl | rfl <;> rw [Nat.mod_eq_of_lt (by omega)] at hl <;> omega

end KolL
