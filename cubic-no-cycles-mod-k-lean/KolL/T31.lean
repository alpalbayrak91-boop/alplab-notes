import KolL.Ifade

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

private theorem genislik_replicate_Q (n : Nat) :
    genislik (List.replicate n Q) = 4 * n := by
  induction n with
  | zero => simp [genislik]
  | succ n ih =>
    rw [List.replicate_succ, genislik_cons, ih]
    simp [Q]
    omega

private theorem replicate_Q_split {n : Nat} {pre post : List Atom} {a : Atom}
    (h : List.replicate n Q = pre ++ a :: post) :
    a = Q ∧ pre.length + post.length + 1 = n ∧
      genislik pre = 4 * pre.length ∧ genislik post = 4 * post.length := by
  induction n generalizing pre with
  | zero =>
    cases pre <;> simp at h
  | succ n ih =>
    cases pre with
    | nil =>
      simp only [List.replicate_succ, List.nil_append, List.cons.injEq] at h
      rcases h with ⟨h1, h2⟩
      refine ⟨h1.symm, ?_, rfl, ?_⟩
      · rw [← h2, List.length_replicate]; simp
      · rw [← h2, genislik_replicate_Q, List.length_replicate]
    | cons y ys =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h
      rcases h with ⟨hy, htail⟩
      rcases ih htail with ⟨ha, hlen, hpre, hpost⟩
      refine ⟨ha, ?_, ?_, hpost⟩
      · simp; omega
      · rw [genislik_cons, ← hy, hpre]
        simp [Q]
        omega

private theorem replicate_Q_split2 {n : Nat} {pre mid post : List Atom} {a b : Atom}
    (h : List.replicate n Q = pre ++ a :: (mid ++ b :: post)) :
    a = Q ∧ b = Q ∧ mid.length + 2 ≤ n ∧ genislik mid = 4 * mid.length := by
  have h1 := replicate_Q_split h
  rcases h1 with ⟨ha, hlen1, _, _⟩
  have h_mid_eq : List.replicate (n - pre.length - 1) Q = mid ++ b :: post := by
    have hdrop := congrArg (List.drop (pre.length + 1)) h
    rw [List.drop_replicate] at hdrop
    have hrhs : List.drop (pre.length + 1) (pre ++ a :: (mid ++ b :: post)) = mid ++ b :: post := by
      have : pre ++ a :: (mid ++ b :: post) = (pre ++ [a]) ++ (mid ++ b :: post) := by simp
      rw [this, List.drop_append_of_le_length]
      · simp
      · simp
    rw [hrhs] at hdrop
    have hsub : n - (pre.length + 1) = n - pre.length - 1 := by omega
    rwa [hsub] at hdrop
  rcases replicate_Q_split h_mid_eq with ⟨hb, hlen2, hmid, _⟩
  exact ⟨ha, hb, by omega, hmid⟩

private theorem replicate_append_eq {α : Type} (a : α) (m k : Nat) :
    List.replicate (m + k) a = List.replicate m a ++ List.replicate k a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih, List.cons_append]

private theorem replicate_split_of_lt {n j : Nat} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    List.replicate n Q = List.replicate (j - 1) Q ++ Q :: List.replicate (n - j) Q := by
  have hsum : (j - 1) + (1 + (n - j)) = n := by omega
  calc List.replicate n Q
      = List.replicate ((j - 1) + (1 + (n - j))) Q := by rw [hsum]
    _ = List.replicate (j - 1) Q ++ List.replicate (1 + (n - j)) Q := replicate_append_eq Q _ _
    _ = List.replicate (j - 1) Q ++ Q :: List.replicate (n - j) Q := by
        rw [Nat.add_comm 1 (n - j), List.replicate_succ]

/-- Teorem 3.1: G_n = D ⊗ Q^n ⊗ D (Kollár–Sarnak çizgesi KS(n + 2)) çevrim uzunlukları:
    {3, 4} ∪ {4j + 2, 4j + 3 : 1 ≤ j ≤ n + 1} ∪ {4n + 8}. -/
theorem T31 : Hedef_T31 := by
  intro n l hn
  constructor
  · intro huz
    rcases huz with h1 | h2 | h3 | h4 | h5 | h6 | h7
    · -- (1) Zincir içi çevrim
      rcases h1 with ⟨pre, a, mid, b, post, ka, kb, hd, hka, hkb, hlen⟩
      rcases replicate_Q_split2 hd with ⟨rfl, rfl, hmlen, hmid⟩
      simp [Q] at hka hkb
      right; right; left
      exact ⟨mid.length + 1, by omega, by omega, Or.inl (by omega)⟩
    · -- (2) Atomun kendi iç çevrimi
      rcases h2 with ⟨a, hamem, hic⟩
      rw [List.mem_replicate] at hamem
      rcases hamem with ⟨_, rfl⟩
      simp [Q] at hic
      right; left; exact hic
    · -- (3) Sol kapaktan a atomuna
      rcases h3 with ⟨pre, a, post, k, p, hd, hk, hp, hlen⟩
      rcases replicate_Q_split hd with ⟨rfl, hlen1, hpre, _⟩
      simp [Q] at hk
      simp [elmas] at hp
      right; right; left
      refine ⟨pre.length + 1, by omega, by omega, ?_⟩
      rcases hp with rfl | rfl
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · -- (4) a atomundan sağ kapağa
      rcases h4 with ⟨pre, a, post, k, p, hd, hk, hp, hlen⟩
      rcases replicate_Q_split hd with ⟨rfl, hlen1, _, hpost⟩
      simp [Q] at hk
      simp [elmas] at hp
      right; right; left
      refine ⟨post.length + 1, by omega, by omega, ?_⟩
      rcases hp with rfl | rfl
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · -- (5) İki kapak arasında tam geçiş
      rcases h5 with ⟨p, p', hp, hp', hlen⟩
      simp [elmas] at hp hp'
      rw [genislik_replicate_Q] at hlen
      rcases hp with rfl | rfl <;> rcases hp' with rfl | rfl
      · right; right; left; exact ⟨n + 1, by omega, by omega, Or.inl (by omega)⟩
      · right; right; left; exact ⟨n + 1, by omega, by omega, Or.inr (by omega)⟩
      · right; right; left; exact ⟨n + 1, by omega, by omega, Or.inr (by omega)⟩
      · right; right; right; omega
    · -- (6) Sol kapak iç çevrimi
      simp [elmas] at h6
      rcases h6 with rfl | rfl
      · left; rfl
      · right; left; rfl
    · -- (7) Sağ kapak iç çevrimi
      simp [elmas] at h7
      rcases h7 with rfl | rfl
      · left; rfl
      · right; left; rfl
  · intro h
    rcases h with rfl | rfl | ⟨j, hj1, hj2, hjl⟩ | rfl
    · right; right; right; right; right; left; simp [elmas]
    · right; right; right; right; right; left; simp [elmas]
    · if hjn : j ≤ n then
        right; right; left
        rcases hjl with rfl | rfl
        · refine ⟨List.replicate (j - 1) Q, Q, List.replicate (n - j) Q, 2, 2,
            replicate_split_of_lt hj1 hjn, by simp [Q], by simp [elmas], ?_⟩
          rw [genislik_replicate_Q]; omega
        · refine ⟨List.replicate (j - 1) Q, Q, List.replicate (n - j) Q, 2, 3,
            replicate_split_of_lt hj1 hjn, by simp [Q], by simp [elmas], ?_⟩
          rw [genislik_replicate_Q]; omega
      else
        have hj_eq : j = n + 1 := by omega
        subst hj_eq
        right; right; right; right; left
        rcases hjl with rfl | rfl
        · refine ⟨2, 2, by simp [elmas], by simp [elmas], ?_⟩
          rw [genislik_replicate_Q]; omega
        · refine ⟨2, 3, by simp [elmas], by simp [elmas], ?_⟩
          rw [genislik_replicate_Q]; omega
    · right; right; right; right; left
      refine ⟨3, 3, by simp [elmas], by simp [elmas], ?_⟩
      rw [genislik_replicate_Q]; omega

end KolL
