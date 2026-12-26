import KolL.Ifade2
import KolL.T31
import KolL.T33
import KolL.T34
import KolL.T35
import KolL.T37
import KolL.T38
import KolL.T32
import KolL.K9
import KolL.K10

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

private theorem genislik_tekrar (s : Nat) (p : List Atom) :
    genislik (tekrar s p) = s * genislik p := by
  induction s with
  | zero => simp [tekrar, genislik]
  | succ s ih =>
    simp [tekrar, genislik_append, ih, Nat.succ_mul]
    omega

private theorem mem_tekrar {s : Nat} {p : List Atom} {a : Atom}
    (h : a ∈ tekrar s p) : a ∈ p := by
  induction s with
  | zero => simp [tekrar] at h
  | succ s ih =>
    simp only [tekrar, List.mem_append] at h
    rcases h with hp | htail
    · exact hp
    · exact ih htail

private theorem le_mul_of_one_le_right (N w : Nat) (hw : 1 ≤ w) :
    N ≤ N * w := by
  have hm := Nat.mul_le_mul_left N hw
  rw [Nat.mul_one] at hm
  exact hm

/-- Sonuç 3.9'un olumsuz yarısının aritmetiği (birleşik teorem): her k ≥ 5 ve her N için
    izinli parçalardan kurulmuş, genişliği en az N olan ve uzunluk listesinde k'nin katı
    bulunmayan kapaklı zincir vardır. -/
theorem M0 : Hedef_M0 := by
  intro k N hk
  if hk5 : k = 5 then
    subst hk5
    refine ⟨elmas, elmas, tekrar N [Q, F [2, 6, 7] [3, 4, 6, 7], Q], ?_, ?_, ?_⟩
    · refine ⟨Or.inl rfl, Or.inl rfl, ?_⟩
      intro a ha
      have hp := mem_tekrar ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inl rfl
    · rw [genislik_tekrar]
      have hw : genislik [Q, F [2, 6, 7] [3, 4, 6, 7], Q] = 10 := by simp [genislik, Q, F]
      rw [hw]; omega
    · exact fun l huz => T38 N l huz
  else if hk6 : k = 6 then
    subst hk6
    refine ⟨H1, elmas, tekrar N [Q, F [2, 3] [3, 4]], ?_, ?_, ?_⟩
    · refine ⟨Or.inr (Or.inl rfl), Or.inl rfl, ?_⟩
      intro a ha
      have hp := mem_tekrar ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
    · rw [genislik_tekrar]
      have hw : genislik [Q, F [2, 3] [3, 4]] = 6 := by simp [genislik, Q, F]
      rw [hw]; omega
    · intro l huz
      have h6 := T37 N l huz
      omega
  else if hk9 : k = 9 then
    subst hk9
    refine ⟨kap9a, kap9b, [R, Q, R, Q, R] ++ tekrar N [Q, R, Q, R, Q, R], ?_, ?_, ?_⟩
    · refine ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr rfl), ?_⟩
      intro a ha
      simp only [List.mem_append] at ha
      rcases ha with hB | hP
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · have hp := mem_tekrar hP
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
    · rw [genislik_append, genislik_tekrar]
      have hB : genislik [R, Q, R, Q, R] = 14 := by simp [genislik, Q, R]
      have hP : genislik [Q, R, Q, R, Q, R] = 18 := by simp [genislik, Q, R]
      rw [hB, hP]; omega
    · exact fun l huz => K9 N l huz
  else if hk10 : k = 10 then
    subst hk10
    refine ⟨elmas, kap10, R :: tekrar N [Q, Q, R], ?_, ?_, ?_⟩
    · refine ⟨Or.inl rfl, Or.inr (Or.inl rfl), ?_⟩
      intro a ha
      simp only [List.mem_cons] at ha
      rcases ha with rfl | hP
      · exact Or.inr (Or.inl rfl)
      · have hp := mem_tekrar hP
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
    · rw [genislik_cons, genislik_tekrar]
      have hR : R.w = 2 := rfl
      have hP : genislik [Q, Q, R] = 10 := by simp [genislik, Q, R]
      rw [hR, hP]; omega
    · exact fun l huz => K10 N l huz
  else
    if hr0 : k % 4 = 0 then
      have hh : 2 ≤ k / 4 := by omega
      have hkeq : k = 4 * (k / 4) := by omega
      refine ⟨elmas, elmas, List.replicate ((k / 4) * N + (k / 4) - 1) Q, ?_, ?_, ?_⟩
      · refine ⟨Or.inl rfl, Or.inl rfl, ?_⟩
        intro a ha
        rw [List.mem_replicate] at ha
        exact Or.inl ha.2
      · rw [genislik_replicate_Q]
        have hmul : 1 * N ≤ (k / 4) * N := Nat.mul_le_mul_right N (by omega)
        rw [Nat.one_mul] at hmul
        omega
      · intro l huz
        rw [hkeq]
        exact T32 (k / 4) N l hh huz
    else if hr1 : k % 4 = 1 then
      have hq : 3 ≤ k / 4 := by omega
      have hkeq : k = 4 * (k / 4) + 1 := by omega
      refine ⟨elmas, elmas,
        List.replicate (k / 4 - 3) Q ++ [R, Q, R] ++
          tekrar N (List.replicate (k / 4 - 1) Q ++ [R] ++ List.replicate (k / 4 - 1) Q ++ [R, Q, R]),
        ?_, ?_, ?_⟩
      · refine ⟨Or.inl rfl, Or.inl rfl, ?_⟩
        intro a ha
        simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with (⟨_, rfl⟩ | (rfl | rfl | rfl)) | hP
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · have hp := mem_tekrar hP
          simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with ((⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩) | (rfl | rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
      · rw [genislik_append, genislik_tekrar]
        have hw : 1 ≤ genislik (List.replicate (k / 4 - 1) Q ++ [R] ++ List.replicate (k / 4 - 1) Q ++ [R, Q, R]) := by
          rw [genislik_append]
          have hRQR : genislik [R, Q, R] = 8 := by simp [genislik, Q, R]
          rw [hRQR]; omega
        have hN := le_mul_of_one_le_right N _ hw
        omega
      · intro l huz
        rw [hkeq]
        exact T35 (k / 4) N l hq huz
    else if hr2 : k % 4 = 2 then
      have ha3 : 3 ≤ k / 4 := by omega
      have hkeq : k = 4 * (k / 4) + 2 := by omega
      refine ⟨elmas, elmas, R :: tekrar N (List.replicate (k / 4) Q ++ [R]), ?_, ?_, ?_⟩
      · refine ⟨Or.inl rfl, Or.inl rfl, ?_⟩
        intro a ha
        simp only [List.mem_cons] at ha
        rcases ha with rfl | hP
        · exact Or.inr (Or.inl rfl)
        · have hp := mem_tekrar hP
          simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hp
          rcases hp with ⟨_, rfl⟩ | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
      · rw [genislik_cons, genislik_tekrar]
        have hw : 1 ≤ genislik (List.replicate (k / 4) Q ++ [R]) := by
          rw [genislik_append]
          have hR : genislik [R] = 2 := by simp [genislik, R]
          rw [hR]; omega
        have hN := le_mul_of_one_le_right N _ hw
        omega
      · intro l huz
        rw [hkeq]
        exact T34 (k / 4) N l ha3 huz
    else
      have hq : 1 ≤ k / 4 := by omega
      have hkeq : k = 4 * (k / 4) + 3 := by omega
      refine ⟨elmas, elmas, R :: tekrar N (List.replicate (2 * (k / 4) + 1) Q ++ [R]), ?_, ?_, ?_⟩
      · refine ⟨Or.inl rfl, Or.inl rfl, ?_⟩
        intro a ha
        simp only [List.mem_cons] at ha
        rcases ha with rfl | hP
        · exact Or.inr (Or.inl rfl)
        · have hp := mem_tekrar hP
          simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hp
          rcases hp with ⟨_, rfl⟩ | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
      · rw [genislik_cons, genislik_tekrar]
        have hw : 1 ≤ genislik (List.replicate (2 * (k / 4) + 1) Q ++ [R]) := by
          rw [genislik_append]
          have hR : genislik [R] = 2 := by simp [genislik, R]
          rw [hR]; omega
        have hN := le_mul_of_one_le_right N _ hw
        omega
      · intro l huz
        rw [hkeq]
        exact T33 (k / 4) N l hq huz

end KolL
