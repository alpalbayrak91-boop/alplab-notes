import Mathlib
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
open scoped BigOperators

namespace XLadder

abbrev V (M : ℕ) := Fin M × Fin 4

/-- Directed edge pattern: block p→q, wire q→p to the next block, p-end at block 0,
q-end at block M-1. -/
def R (M : ℕ) (u v : V M) : Prop :=
  (u.1.val = v.1.val ∧ u.2.val < 2 ∧ 2 ≤ v.2.val) ∨
  (u.2.val = 2 ∧ v.2.val = 0 ∧ u.1.val + 1 = v.1.val) ∨
  (u.2.val = 3 ∧ v.2.val = 1 ∧ u.1.val + 1 = v.1.val) ∨
  (u.1.val = 0 ∧ v.1.val = 0 ∧ u.2.val = 0 ∧ v.2.val = 1) ∨
  (u.1.val + 1 = M ∧ v.1.val + 1 = M ∧ u.2.val = 2 ∧ v.2.val = 3)

def Adj (M : ℕ) (u v : V M) : Prop := R M u v ∨ R M v u

instance (M : ℕ) : DecidableRel (Adj M) := by
  intro u v
  unfold Adj R
  infer_instance

lemma R_irrefl (M : ℕ) (u : V M) : ¬ R M u u := by
  intro h
  rcases h with ⟨_, h1, h2⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩ <;> omega

lemma Adj_irrefl (M : ℕ) (u : V M) : ¬ Adj M u u := by
  intro h
  exact h.elim (R_irrefl M u) (R_irrefl M u)

def G (M : ℕ) : SimpleGraph (V M) where
  Adj := Adj M
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨Adj_irrefl M⟩

abbrev IsBlock (M : ℕ) (u v : V M) : Prop :=
  u.1.val = v.1.val ∧ ((u.2.val < 2 ∧ 2 ≤ v.2.val) ∨ (v.2.val < 2 ∧ 2 ≤ u.2.val))

abbrev IsWire (M : ℕ) (u v : V M) : Prop :=
  (u.2.val = 2 ∧ v.2.val = 0 ∧ u.1.val + 1 = v.1.val) ∨
  (u.2.val = 3 ∧ v.2.val = 1 ∧ u.1.val + 1 = v.1.val) ∨
  (v.2.val = 2 ∧ u.2.val = 0 ∧ v.1.val + 1 = u.1.val) ∨
  (v.2.val = 3 ∧ u.2.val = 1 ∧ v.1.val + 1 = u.1.val)

abbrev IsPEnd (M : ℕ) (u v : V M) : Prop :=
  u.1.val = 0 ∧ v.1.val = 0 ∧
    ((u.2.val = 0 ∧ v.2.val = 1) ∨ (u.2.val = 1 ∧ v.2.val = 0))

abbrev IsQEnd (M : ℕ) (u v : V M) : Prop :=
  u.1.val + 1 = M ∧ v.1.val + 1 = M ∧
    ((u.2.val = 2 ∧ v.2.val = 3) ∨ (u.2.val = 3 ∧ v.2.val = 2))

lemma R_block_or_wire_or_end (M : ℕ) (u v : V M) (h : R M u v) :
    IsBlock M u v ∨ IsWire M u v ∨ IsPEnd M u v ∨ IsQEnd M u v := by
  rcases h with h | h | h | h | h
  · exact Or.inl ⟨h.1, Or.inl ⟨h.2.1, h.2.2⟩⟩
  · exact Or.inr (Or.inl (Or.inl h))
  · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inl ⟨h.1, ⟨h.2.1, Or.inl ⟨h.2.2.1, h.2.2.2⟩⟩⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h.1, ⟨h.2.1, Or.inl ⟨h.2.2.1, h.2.2.2⟩⟩⟩))

lemma IsBlock_symm (M : ℕ) (u v : V M) : IsBlock M u v ↔ IsBlock M v u := by
  unfold IsBlock; constructor <;> intro h <;> omega

lemma IsWire_symm (M : ℕ) (u v : V M) : IsWire M u v ↔ IsWire M v u := by
  unfold IsWire; constructor <;> intro h <;> omega

lemma IsPEnd_symm (M : ℕ) (u v : V M) : IsPEnd M u v ↔ IsPEnd M v u := by
  unfold IsPEnd; constructor <;> intro h <;> omega

lemma IsQEnd_symm (M : ℕ) (u v : V M) : IsQEnd M u v ↔ IsQEnd M v u := by
  unfold IsQEnd; constructor <;> intro h <;> omega

lemma Adj.category (M : ℕ) (u v : V M) (h : Adj M u v) :
    IsBlock M u v ∨ IsWire M u v ∨ IsPEnd M u v ∨ IsQEnd M u v := by
  rcases h with h | h
  · exact R_block_or_wire_or_end M u v h
  · rcases R_block_or_wire_or_end M v u h with h' | h' | h' | h'
    · exact Or.inl ((IsBlock_symm M u v).mpr h')
    · exact Or.inr (Or.inl ((IsWire_symm M u v).mpr h'))
    · exact Or.inr (Or.inr (Or.inl ((IsPEnd_symm M u v).mpr h')))
    · exact Or.inr (Or.inr (Or.inr ((IsQEnd_symm M u v).mpr h')))

end XLadder

namespace XLadder

/-- Auxiliary ZMod facts for cycles of length at least 3. -/
lemma zmod_shift_ne (k : ℕ) [NeZero k] (hk : 3 ≤ k) (x : ZMod k) : x + 1 ≠ x := by
  intro h
  have h1 : (1 : ZMod k) = 0 := by
    calc (1 : ZMod k) = (x + 1) - x := by ring
      _ = x - x := by rw [h]
      _ = 0 := by ring
  have hdvd : k ∣ 1 := (ZMod.natCast_eq_zero_iff 1 k).mp (by simpa using h1)
  have hle := Nat.le_of_dvd (by decide : 0 < 1) hdvd
  omega

lemma zmod_two_ne_zero (k : ℕ) [NeZero k] (hk : 3 ≤ k) : (2 : ZMod k) ≠ 0 := by
  intro h
  have hdvd : k ∣ 2 := (ZMod.natCast_eq_zero_iff 2 k).mp h
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hdvd
  omega

lemma zmod_shift_ne_zero (k : ℕ) [NeZero k] (hk : 3 ≤ k) (x : ZMod k) :
    x + 1 ≠ x ∧ x + 1 ≠ x + 2 := by
  constructor
  · exact zmod_shift_ne k hk x
  · intro h
    have h1 : (1 : ZMod k) = 0 := by
      calc (1 : ZMod k) = (x + 2) - (x + 1) := by ring
        _ = (x + 1) - (x + 1) := by rw [h]
        _ = 0 := by ring
    have hz : (1 : ZMod k) ≠ 0 := by simpa using (zmod_shift_ne k hk 0)
    exact hz h1

end XLadder

namespace XLadder

lemma IsBlock_not_Wire (M : ℕ) (u v : V M) : IsBlock M u v → ¬ IsWire M u v := by
  intro hb hw; unfold IsBlock at hb; unfold IsWire at hw; omega

lemma IsBlock_not_PEnd (M : ℕ) (u v : V M) : IsBlock M u v → ¬ IsPEnd M u v := by
  intro hb hp; unfold IsBlock at hb; unfold IsPEnd at hp; omega

lemma IsBlock_not_QEnd (M : ℕ) (u v : V M) : IsBlock M u v → ¬ IsQEnd M u v := by
  intro hb hq; unfold IsBlock at hb; unfold IsQEnd at hq; omega

lemma IsWire_not_PEnd (M : ℕ) (u v : V M) : IsWire M u v → ¬ IsPEnd M u v := by
  intro hw hp; unfold IsWire at hw; unfold IsPEnd at hp; omega

lemma IsWire_not_QEnd (M : ℕ) (u v : V M) : IsWire M u v → ¬ IsQEnd M u v := by
  intro hw hq; unfold IsWire at hw; unfold IsQEnd at hq; omega

lemma IsPEnd_not_QEnd (M : ℕ) (u v : V M) : IsPEnd M u v → ¬ IsQEnd M u v := by
  intro hp hq; unfold IsPEnd at hp; unfold IsQEnd at hq; omega

lemma Adj_block_val (M : ℕ) (u v : V M) (h : Adj M u v) :
    u.1.val = v.1.val ∨ u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val := by
  rcases h.category with hb | hw | hp | hq
  · exact Or.inl hb.1
  · unfold IsWire at hw; omega
  · unfold IsPEnd at hp; omega
  · unfold IsQEnd at hq; omega

/-- A simple cycle of length k, represented by an injective cyclic vertex sequence. -/
structure Cyc (M k : ℕ) (c : ZMod k → V M) : Prop where
  hk : 3 ≤ k
  inj : Function.Injective c
  adj : ∀ x : ZMod k, (G M).Adj (c x) (c (x + 1))

namespace Cyc

variable {M k : ℕ} {c : ZMod k → V M}

lemma shift_ne (hc : Cyc M k c) (x : ZMod k) : c x ≠ c (x + 1) := by
  intro h
  have hadj := hc.adj x
  rw [h] at hadj
  exact (G M).loopless.irrefl (c (x + 1)) hadj

lemma pos_eq_of_sameEdge (hc : Cyc M k c) {x y : ZMod k}
    (h : (c x = c y ∧ c (x + 1) = c (y + 1)) ∨
         (c x = c (y + 1) ∧ c (x + 1) = c y)) : x = y := by
  haveI : NeZero k := ⟨by have := hc.hk; omega⟩
  rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact hc.inj h1
  · have hx : x = y + 1 := hc.inj h1
    have hy : x + 1 = y := hc.inj h2
    have hy2 : y + 2 = y := by
      calc y + 2 = (y + 1) + 1 := by ring
        _ = x + 1 := by rw [← hx]
        _ = y := hy
    have h2z : (2 : ZMod k) = 0 := by
      calc (2 : ZMod k) = (y + 2) - y := by ring
        _ = y - y := by rw [hy2]
        _ = 0 := by ring
    exact absurd h2z (zmod_two_ne_zero k hc.hk)

end Cyc

end XLadder

namespace XLadder

abbrev cutSide (M : ℕ) (t : Fin M) (v : V M) : Bool := decide (v.1.val ≤ t.val)

abbrev Cross (M k : ℕ) (c : ZMod k → V M) (t : Fin M) (x : ZMod k) : Prop :=
  cutSide M t (c x) ≠ cutSide M t (c (x + 1))

abbrev WireCut (M k : ℕ) (c : ZMod k → V M) (t : Fin M) (x : ZMod k) : Prop :=
  IsWire M (c x) (c (x + 1)) ∧
    (((c x).1.val = t.val ∧ (c (x + 1)).1.val = t.val + 1) ∨
     ((c (x + 1)).1.val = t.val ∧ (c x).1.val = t.val + 1))

lemma decide_ne_iff_prop (P Q : Prop) [Decidable P] [Decidable Q] :
    (decide P ≠ decide Q) ↔ ((P ∧ ¬ Q) ∨ (Q ∧ ¬ P)) := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]

namespace Cyc

variable {M k : ℕ} {c : ZMod k → V M}

lemma cross_iff_wireCut (hc : Cyc M k c) (t : Fin M) (x : ZMod k) :
    Cross M k c t x ↔ WireCut M k c t x := by
  haveI : NeZero k := ⟨by have := hc.hk; omega⟩
  unfold Cross WireCut
  have hdec : (cutSide M t (c x) ≠ cutSide M t (c (x + 1))) ↔
      (((c x).1.val ≤ t.val) ∧ ¬ ((c (x + 1)).1.val ≤ t.val) ∨
       (((c (x + 1)).1.val ≤ t.val) ∧ ¬ ((c x).1.val ≤ t.val))) := by
    unfold cutSide
    exact decide_ne_iff_prop _ _
  rw [hdec]
  constructor
  · rintro (h | h)
    · have hne : (c x).1.val ≠ (c (x + 1)).1.val := by omega
      have hstep := Adj_block_val M _ _ (hc.adj x)
      have hval : (c x).1.val = t.val ∧ (c (x + 1)).1.val = t.val + 1 := by omega
      have hw : IsWire M (c x) (c (x + 1)) := by
        rcases (hc.adj x).category with hb | hw | hp | hq
        · exact absurd hb.1 hne
        · exact hw
        · exact absurd (by have := hp.1; have := hp.2.1; omega) hne
        · exact absurd (by have := hq.1; have := hq.2.1; omega) hne
      exact ⟨hw, Or.inl ⟨hval.1, hval.2⟩⟩
    · have hne : (c x).1.val ≠ (c (x + 1)).1.val := by omega
      have hstep := Adj_block_val M _ _ (hc.adj x)
      have hval : (c (x + 1)).1.val = t.val ∧ (c x).1.val = t.val + 1 := by omega
      have hw : IsWire M (c x) (c (x + 1)) := by
        rcases (hc.adj x).category with hb | hw | hp | hq
        · exact absurd hb.1 hne
        · exact hw
        · exact absurd (by have := hp.1; have := hp.2.1; omega) hne
        · exact absurd (by have := hq.1; have := hq.2.1; omega) hne
      exact ⟨hw, Or.inr ⟨hval.1, hval.2⟩⟩
  · rintro ⟨hw, hpair | hpair⟩
    · rcases hpair with ⟨hu, hv⟩
      left
      constructor
      · omega
      · omega
    · rcases hpair with ⟨hv, hu⟩
      right
      constructor
      · omega
      · omega

end Cyc

end XLadder

namespace XLadder

lemma sum_indicator_zmod2 (k : ℕ) [NeZero k] (f : ZMod k → Bool) :
    (∑ x : ZMod k, (if f x ≠ f (x + 1) then (1 : ZMod 2) else 0))
      = (((Finset.univ.filter (fun x : ZMod k => f x ≠ f (x + 1))).card : ℕ) : ZMod 2) := by
  rw [← Finset.sum_filter]
  simp [Finset.sum_const, nsmul_eq_mul]

lemma bool_trans_even (k : ℕ) [NeZero k] (f : ZMod k → Bool) :
    Even ((Finset.univ.filter (fun x : ZMod k => f x ≠ f (x + 1))).card) := by
  classical
  let g : ZMod k → ZMod 2 := fun x => if f x then 1 else 0
  have hsum : (∑ x : ZMod k, (g (x + 1) - g x)) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hshift : (∑ x : ZMod k, g (x + 1)) = ∑ x : ZMod k, g x := by
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod k)) g
    rw [hshift, sub_self]
  have hterm : ∀ x : ZMod k, g (x + 1) - g x = if f x ≠ f (x + 1) then (1 : ZMod 2) else 0 := by
    intro x
    cases hx : f x <;> cases hy : f (x + 1) <;> simp [g, hx, hy]
  have hsum2 : (∑ x : ZMod k, (if f x ≠ f (x + 1) then (1 : ZMod 2) else 0)) = 0 := by
    calc (∑ x : ZMod k, (if f x ≠ f (x + 1) then (1 : ZMod 2) else 0))
        = ∑ x : ZMod k, (g (x + 1) - g x) := by
          apply Finset.sum_congr rfl; intro x _; exact (hterm x).symm
      _ = 0 := hsum
  have hcast : (((Finset.univ.filter (fun x : ZMod k => f x ≠ f (x + 1))).card : ℕ) : ZMod 2) = 0 := by
    rw [← sum_indicator_zmod2 k f, hsum2]
  exact (ZMod.natCast_eq_zero_iff_even).mp hcast

lemma bool_const_of_no_trans (k : ℕ) [NeZero k] (f : ZMod k → Bool)
    (h : ∀ x : ZMod k, f x = f (x + 1)) : ∀ x : ZMod k, f x = f 0 := by
  intro x
  have hstep : ∀ n : ℕ, f (n : ZMod k) = f 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc f ((n + 1 : ℕ) : ZMod k) = f ((n : ZMod k) + 1) := by rw [Nat.cast_add, Nat.cast_one]
        _ = f (n : ZMod k) := (h (n : ZMod k)).symm
        _ = f 0 := ih
  calc f x = f ((x.val : ℕ) : ZMod k) := by rw [ZMod.natCast_zmod_val x]
    _ = f 0 := hstep x.val

def transCount (M k : ℕ) [NeZero k] (c : ZMod k → V M) (t : Fin M) : ℕ :=
  (Finset.univ.filter (fun x : ZMod k => Cross M k c t x)).card

def cutCount (M k : ℕ) [NeZero k] (c : ZMod k → V M) (t : Fin M) : ℕ :=
  (Finset.univ.filter (fun x : ZMod k => WireCut M k c t x)).card

namespace Cyc

variable {M k : ℕ} [NeZero k] {c : ZMod k → V M}

lemma cutCount_eq_transCount (hc : Cyc M k c) (t : Fin M) :
    cutCount M k c t = transCount M k c t := by
  unfold cutCount transCount
  congr 1
  apply Finset.filter_congr
  intro x _
  exact (hc.cross_iff_wireCut t x).symm

lemma transCount_even (hc : Cyc M k c) (t : Fin M) :
    Even (transCount M k c t) := by
  unfold transCount
  simpa [Cross] using bool_trans_even k (fun x => cutSide M t (c x))

lemma cutSide_eq_true_iff (t : Fin M) (v : V M) :
    cutSide M t v = true ↔ v.1.val ≤ t.val := by
  unfold cutSide
  simp only [decide_eq_true_eq]

lemma cutSide_eq_false_iff (t : Fin M) (v : V M) :
    cutSide M t v = false ↔ t.val < v.1.val := by
  unfold cutSide
  simp only [decide_eq_false_iff_not]
  omega

lemma transCount_eq_zero_iff (hc : Cyc M k c) (t : Fin M) :
    transCount M k c t = 0 ↔
      (∀ x : ZMod k, (c x).1.val ≤ t.val) ∨ (∀ x : ZMod k, t.val < (c x).1.val) := by
  classical
  constructor
  · intro hzero
    have hempty : (Finset.univ.filter (fun x : ZMod k => Cross M k c t x)) = ∅ := by
      have hc0 : (Finset.univ.filter (fun x : ZMod k => Cross M k c t x)).card = 0 := hzero
      exact Finset.card_eq_zero.mp hc0
    have hno : ∀ x : ZMod k, ¬ Cross M k c t x := by
      intro x hx
      have hmem : x ∈ Finset.univ.filter (fun x : ZMod k => Cross M k c t x) := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ x, hx⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty x hmem
    have hstep : ∀ x : ZMod k, cutSide M t (c x) = cutSide M t (c (x + 1)) := by
      intro x
      by_contra hne
      exact hno x hne
    have hconst := bool_const_of_no_trans k (fun x => cutSide M t (c x)) hstep
    cases h0 : cutSide M t (c 0)
    · right
      intro x
      have hx : cutSide M t (c x) = false := by rw [hconst x, h0]
      exact (cutSide_eq_false_iff t (c x)).mp hx
    · left
      intro x
      have hx : cutSide M t (c x) = true := by rw [hconst x, h0]
      exact (cutSide_eq_true_iff t (c x)).mp hx
  · intro h
    unfold transCount
    have hempty : (Finset.univ.filter (fun x : ZMod k => Cross M k c t x)) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro x _
      unfold Cross
      rcases h with h | h
      · have hx : cutSide M t (c x) = true := (cutSide_eq_true_iff t (c x)).mpr (h x)
        have hy : cutSide M t (c (x + 1)) = true := (cutSide_eq_true_iff t (c (x + 1))).mpr (h (x + 1))
        rw [hx, hy]; simp
      · have hx : cutSide M t (c x) = false := (cutSide_eq_false_iff t (c x)).mpr (h x)
        have hy : cutSide M t (c (x + 1)) = false := (cutSide_eq_false_iff t (c (x + 1))).mpr (h (x + 1))
        rw [hx, hy]; simp
    rw [hempty]; simp

lemma cutCount_eq_zero_iff (hc : Cyc M k c) (t : Fin M) :
    cutCount M k c t = 0 ↔
      (∀ x : ZMod k, (c x).1.val ≤ t.val) ∨ (∀ x : ZMod k, t.val < (c x).1.val) := by
  rw [hc.cutCount_eq_transCount t, hc.transCount_eq_zero_iff t]

end Cyc

end XLadder

namespace XLadder

lemma zmod_add_two_ne (k : ℕ) [NeZero k] (hk : 3 ≤ k) (y : ZMod k) : y + 2 ≠ y := by
  intro h
  have h2 : (2 : ZMod k) = 0 := by
    calc (2 : ZMod k) = (y + 2) - y := by ring
      _ = y - y := by rw [h]
      _ = 0 := by ring
  exact zmod_two_ne_zero k hk h2

lemma Adj_symm (M : ℕ) (u v : V M) (h : Adj M u v) : Adj M v u := Or.symm h

lemma adj_right_of_q (M : ℕ) (t : Fin M) (a : Fin 4) (ha : a.val = 2 ∨ a.val = 3)
    (w : V M) (hw : w.1.val = t.val + 1) (hadj : Adj M (t, a) w) :
    w.2.val = a.val - 2 := by
  have hcat := hadj.category
  have htval : ((t, a) : V M).1.val = t.val := rfl
  rcases hcat with hb | hwire | hp | hq
  · unfold IsBlock at hb
    rcases hb with ⟨hbeq, hb1 | hb2⟩ <;> omega
  · unfold IsWire at hwire
    rcases hwire with h | h | h | h <;>
    (rcases h with ⟨h1, h2, h3⟩; dsimp at h1 h2 h3; omega)
  · unfold IsPEnd at hp
    rcases hp with ⟨hp1, hp2, hp3 | hp3⟩ <;> omega
  · unfold IsQEnd at hq
    rcases hq with ⟨hq1, hq2, hq3 | hq3⟩ <;> omega

lemma eq_of_adj_right_two (M : ℕ) (t : Fin M) (a : Fin 4) (ha : a.val = 2 ∨ a.val = 3)
    {w1 w2 : V M} (h1b : w1.1.val = t.val + 1) (h2b : w2.1.val = t.val + 1)
    (h1 : Adj M (t, a) w1) (h2 : Adj M (t, a) w2) : w1 = w2 := by
  have e1 := adj_right_of_q M t a ha w1 h1b h1
  have e2 := adj_right_of_q M t a ha w2 h2b h2
  apply Prod.ext
  · exact Fin.ext (by omega)
  · exact Fin.ext (by omega)

lemma wire_left_local (M : ℕ) (t : Fin M) {u v : V M}
    (hw : IsWire M u v) (hu : u.1 = t) (hv : v.1.val = t.val + 1) :
    (u.2.val = 2 ∧ v.2.val = 0) ∨ (u.2.val = 3 ∧ v.2.val = 1) := by
  have huval : u.1.val = t.val := by rw [hu]
  unfold IsWire at hw
  omega

lemma wire_right_local (M : ℕ) (t : Fin M) {u v : V M}
    (hw : IsWire M u v) (hv : v.1 = t) (hu : u.1.val = t.val + 1) :
    (v.2.val = 2 ∧ u.2.val = 0) ∨ (v.2.val = 3 ∧ u.2.val = 1) := by
  have hvval : v.1.val = t.val := by rw [hv]
  unfold IsWire at hw
  omega

def leftEndpoint (M k : ℕ) (c : ZMod k → V M) (t : Fin M) (x : ZMod k) : V M :=
  if (c x).1 = t then c x else c (x + 1)

def rightEndpoint (M k : ℕ) (c : ZMod k → V M) (t : Fin M) (x : ZMod k) : V M :=
  if (c x).1 = t then c (x + 1) else c x

lemma leftEndpoint_pair (M k : ℕ) (c : ZMod k → V M) (t : Fin M) (x : ZMod k) :
    (leftEndpoint M k c t x = c x ∧ rightEndpoint M k c t x = c (x + 1)) ∨
    (leftEndpoint M k c t x = c (x + 1) ∧ rightEndpoint M k c t x = c x) := by
  unfold leftEndpoint rightEndpoint
  by_cases h : (c x).1 = t <;> simp [h]

lemma endpoints_adj (hc : Cyc M k c) (t : Fin M) (x : ZMod k) :
    Adj M (leftEndpoint M k c t x) (rightEndpoint M k c t x) := by
  rcases leftEndpoint_pair M k c t x with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; exact hc.adj x
  · rw [h1, h2]; exact Adj_symm M _ _ (hc.adj x)

namespace Cyc

variable {M k : ℕ} {c : ZMod k → V M}

lemma wireCut_left_spec (hx : WireCut M k c t x) :
    (leftEndpoint M k c t x).1 = t ∧
    ((leftEndpoint M k c t x).2.val = 2 ∨ (leftEndpoint M k c t x).2.val = 3) ∧
    (rightEndpoint M k c t x).1.val = t.val + 1 := by
  rcases hx with ⟨hw, hpair | hpair⟩
  · rcases hpair with ⟨hu, hv⟩
    have huFin : (c x).1 = t := Fin.ext hu
    have hl : leftEndpoint M k c t x = c x := by simp [leftEndpoint, huFin]
    have hr : rightEndpoint M k c t x = c (x + 1) := by simp [rightEndpoint, huFin]
    have hloc := wire_left_local M t hw huFin hv
    rw [hl, hr]
    refine ⟨huFin, ?_, hv⟩
    omega
  · rcases hpair with ⟨hv, hu⟩
    have hvFin : (c (x + 1)).1 = t := Fin.ext hv
    have hne : ¬ ((c x).1 = t) := by
      intro h
      have hval := congrArg Fin.val h
      omega
    have hl : leftEndpoint M k c t x = c (x + 1) := by simp [leftEndpoint, hne]
    have hr : rightEndpoint M k c t x = c x := by simp [rightEndpoint, hne]
    have hloc := wire_right_local M t hw hvFin hu
    rw [hl, hr]
    refine ⟨hvFin, ?_, hu⟩
    omega

lemma wireCut_leftEndpoint_inj (hc : Cyc M k c) (t : Fin M) {x y : ZMod k}
    (hx : WireCut M k c t x) (hy : WireCut M k c t y)
    (heq : leftEndpoint M k c t x = leftEndpoint M k c t y) : x = y := by
  haveI : NeZero k := ⟨by have := hc.hk; omega⟩
  have sx := wireCut_left_spec (c := c) (t := t) hx
  have sy := wireCut_left_spec (c := c) (t := t) hy
  let a : Fin 4 := (leftEndpoint M k c t x).2
  have ha : a.val = 2 ∨ a.val = 3 := sx.2.1
  have hvx : leftEndpoint M k c t x = (t, a) := Prod.ext sx.1 rfl
  have hvy : leftEndpoint M k c t y = (t, a) := by rw [← heq]; exact hvx
  have hadjx : Adj M (t, a) (rightEndpoint M k c t x) := by
    rw [← hvx]; exact endpoints_adj hc t x
  have hadjy : Adj M (t, a) (rightEndpoint M k c t y) := by
    rw [← hvy]; exact endpoints_adj hc t y
  have hright : rightEndpoint M k c t x = rightEndpoint M k c t y :=
    eq_of_adj_right_two M t a ha sx.2.2 sy.2.2 hadjx hadjy
  rcases leftEndpoint_pair M k c t x with ⟨px1, px2⟩ | ⟨px1, px2⟩ <;>
  rcases leftEndpoint_pair M k c t y with ⟨py1, py2⟩ | ⟨py1, py2⟩
  · apply hc.pos_eq_of_sameEdge
    left; constructor
    · rw [← px1, ← py1, heq]
    · rw [← px2, ← py2, hright]
  · apply hc.pos_eq_of_sameEdge
    right; constructor
    · rw [← px1, heq, py1]
    · rw [← px2, hright, py2]
  · apply hc.pos_eq_of_sameEdge
    right; constructor
    · rw [← px2, hright, py2]
    · rw [← px1, heq, py1]
  · apply hc.pos_eq_of_sameEdge
    left; constructor
    · rw [← px2, hright, py2]
    · rw [← px1, heq, py1]

end Cyc

end XLadder

namespace XLadder
namespace Cyc

variable {M k : ℕ} [NeZero k] {c : ZMod k → V M}

lemma cutCount_le_two (hc : Cyc M k c) (t : Fin M) :
    cutCount M k c t ≤ 2 := by
  classical
  let S : Finset (ZMod k) := Finset.univ.filter (fun x => WireCut M k c t x)
  have hS : S.card = cutCount M k c t := rfl
  have hinj : Set.InjOn (fun x => leftEndpoint M k c t x) (S : Set (ZMod k)) := by
    intro x hx y hy hxy
    have hxS : x ∈ S := hx
    have hyS : y ∈ S := hy
    have hxw : WireCut M k c t x := (Finset.mem_filter.mp hxS).2
    have hyw : WireCut M k c t y := (Finset.mem_filter.mp hyS).2
    exact wireCut_leftEndpoint_inj hc t hxw hyw hxy
  have hsub : S.image (fun x => leftEndpoint M k c t x) ⊆
      ({(t, (⟨2, by omega⟩ : Fin 4)), (t, (⟨3, by omega⟩ : Fin 4))} : Finset (V M)) := by
    intro v hv
    rw [Finset.mem_image] at hv
    rcases hv with ⟨x, hxS, rfl⟩
    have hxw : WireCut M k c t x := (Finset.mem_filter.mp hxS).2
    have hs := wireCut_left_spec (c := c) (t := t) hxw
    have hloc := hs.2.1
    have hblk := hs.1
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases hloc with h2 | h3
    · left
      apply Prod.ext
      · exact hblk
      · exact Fin.ext h2
    · right
      apply Prod.ext
      · exact hblk
      · exact Fin.ext h3
  have hle2 : ({(t, (⟨2, by omega⟩ : Fin 4)), (t, (⟨3, by omega⟩ : Fin 4))} : Finset (V M)).card ≤ 2 :=
    Finset.card_le_two
  calc cutCount M k c t = S.card := hS.symm
    _ = (S.image (fun x => leftEndpoint M k c t x)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ 2 := le_trans (Finset.card_le_card hsub) hle2

lemma cutCount_eq_two_of_both_sides (hc : Cyc M k c) (t : Fin M)
    (hleft : ∃ x : ZMod k, (c x).1.val ≤ t.val)
    (hright : ∃ y : ZMod k, t.val < (c y).1.val) :
    cutCount M k c t = 2 := by
  have hne : cutCount M k c t ≠ 0 := by
    intro hzero
    have h := (hc.cutCount_eq_zero_iff t).mp hzero
    rcases h with h | h
    · rcases hright with ⟨y, hy⟩
      have := h y
      omega
    · rcases hleft with ⟨x, hx⟩
      have := h x
      omega
  have heven : Even (cutCount M k c t) := by
    rw [hc.cutCount_eq_transCount t]
    exact hc.transCount_even t
  have hle := hc.cutCount_le_two t
  rcases heven with ⟨m, hm⟩
  omega

lemma cutCount_eq_zero_of_all_left (hc : Cyc M k c) (t : Fin M)
    (h : ∀ x : ZMod k, (c x).1.val ≤ t.val) : cutCount M k c t = 0 := by
  rw [hc.cutCount_eq_zero_iff t]
  exact Or.inl h

lemma cutCount_eq_zero_of_all_right (hc : Cyc M k c) (t : Fin M)
    (h : ∀ x : ZMod k, t.val < (c x).1.val) : cutCount M k c t = 0 := by
  rw [hc.cutCount_eq_zero_iff t]
  exact Or.inr h

end Cyc
end XLadder

namespace XLadder


end XLadder

namespace XLadder

def pCount (M k : ℕ) [NeZero k] (c : ZMod k → V M) (t : Fin M) : ℕ :=
  (Finset.univ.filter (fun x : ZMod k => (c x).1 = t)).card

def mCount (M k : ℕ) [NeZero k] (c : ZMod k → V M) (t : Fin M) : ℕ :=
  (Finset.univ.filter (fun x : ZMod k =>
    IsBlock M (c x) (c (x + 1)) ∧ (c x).1 = t)).card

abbrev endEdge (M : ℕ) (u v : V M) : Prop := IsPEnd M u v ∨ IsQEnd M u v

def eCount (M k : ℕ) [NeZero k] (c : ZMod k → V M) (t : Fin M) : ℕ :=
  (Finset.univ.filter (fun x : ZMod k =>
    endEdge M (c x) (c (x + 1)) ∧ (c x).1 = t)).card

abbrev LeftWire (M k : ℕ) (c : ZMod k → V M) (t : Fin M) (x : ZMod k) : Prop :=
  IsWire M (c x) (c (x + 1)) ∧
    (((c x).1.val + 1 = t.val ∧ (c (x + 1)).1.val = t.val) ∨
     ((c (x + 1)).1.val + 1 = t.val ∧ (c x).1.val = t.val))

def lwCount (M k : ℕ) [NeZero k] (c : ZMod k → V M) (t : Fin M) : ℕ :=
  (Finset.univ.filter (fun x : ZMod k => LeftWire M k c t x)).card


end XLadder

namespace XLadder
namespace Cyc

variable {M k : ℕ} [NeZero k] {c : ZMod k → V M}

lemma incidence_pointwise (hc : Cyc M k c) (t : Fin M) (x : ZMod k) :
    (if (c x).1 = t then (1 : ℕ) else 0) + (if (c (x + 1)).1 = t then 1 else 0)
    = (if IsBlock M (c x) (c (x + 1)) ∧ (c x).1 = t then 2 else 0)
      + (if endEdge M (c x) (c (x + 1)) ∧ (c x).1 = t then 2 else 0)
      + (if LeftWire M k c t x then 1 else 0)
      + (if WireCut M k c t x then 1 else 0) := by
  classical
  have hadj := hc.adj x
  rcases hadj.category with hb | hw | hp | hq
  · have hnw : ¬ IsWire M (c x) (c (x + 1)) := IsBlock_not_Wire M _ _ hb
    have hnp : ¬ IsPEnd M (c x) (c (x + 1)) := IsBlock_not_PEnd M _ _ hb
    have hnq : ¬ IsQEnd M (c x) (c (x + 1)) := IsBlock_not_QEnd M _ _ hb
    have hbF : (c x).1 = (c (x + 1)).1 := Fin.ext hb.1
    have hLW : ¬ LeftWire M k c t x := fun h => hnw h.1
    have hWC : ¬ WireCut M k c t x := fun h => hnw h.1
    have hnE : ¬ endEdge M (c x) (c (x + 1)) := by
      intro h; rcases h with h | h; exact hnp h; exact hnq h
    by_cases ht : (c x).1 = t
    · have ht2 : (c (x + 1)).1 = t := by rw [← hbF]; exact ht
      have hblk : IsBlock M (c x) (c (x + 1)) ∧ (c x).1 = t := ⟨hb, ht⟩
      have hnend : ¬ (endEdge M (c x) (c (x + 1)) ∧ (c x).1 = t) := fun h => hnE h.1
      rw [if_pos ht, if_pos ht2, if_pos hblk, if_neg hnend, if_neg hLW, if_neg hWC]
    · have ht2 : (c (x + 1)).1 ≠ t := by
        intro h; apply ht; rw [hbF]; exact h
      have hblk : ¬ (IsBlock M (c x) (c (x + 1)) ∧ (c x).1 = t) := fun h => ht h.2
      have hnend : ¬ (endEdge M (c x) (c (x + 1)) ∧ (c x).1 = t) := fun h => hnE h.1
      rw [if_neg ht, if_neg ht2, if_neg hblk, if_neg hnend, if_neg hLW, if_neg hWC]
  · have hnb : ¬ IsBlock M (c x) (c (x + 1)) := fun h => IsBlock_not_Wire M _ _ h hw
    have hnp : ¬ IsPEnd M (c x) (c (x + 1)) := IsWire_not_PEnd M _ _ hw
    have hnq : ¬ IsQEnd M (c x) (c (x + 1)) := IsWire_not_QEnd M _ _ hw
    have hstep : (c x).1.val + 1 = (c (x + 1)).1.val ∨
        (c (x + 1)).1.val + 1 = (c x).1.val := by
      unfold IsWire at hw; omega
    simp only [Fin.ext_iff, endEdge, LeftWire, WireCut, hw, hnb, hnp, hnq,
      true_and, false_and, or_false, false_or, if_false]
    split_ifs <;> omega
  · have hnb : ¬ IsBlock M (c x) (c (x + 1)) := fun h => IsBlock_not_PEnd M _ _ h hp
    have hnw : ¬ IsWire M (c x) (c (x + 1)) := fun h => IsWire_not_PEnd M _ _ h hp
    have hnq : ¬ IsQEnd M (c x) (c (x + 1)) := fun h => IsPEnd_not_QEnd M _ _ hp h
    have hbF : (c x).1 = (c (x + 1)).1 := by
      apply Fin.ext; have := hp.1; have := hp.2.1; omega
    have hLW : ¬ LeftWire M k c t x := fun h => hnw h.1
    have hWC : ¬ WireCut M k c t x := fun h => hnw h.1
    by_cases ht : (c x).1 = t
    · have ht2 : (c (x + 1)).1 = t := by rw [← hbF]; exact ht
      have hblk : ¬ (IsBlock M (c x) (c (x + 1)) ∧ (c x).1 = t) := fun h => hnb h.1
      have hend : endEdge M (c x) (c (x + 1)) ∧ (c x).1 = t := ⟨Or.inl hp, ht⟩
      rw [if_pos ht, if_pos ht2, if_neg hblk, if_pos hend, if_neg hLW, if_neg hWC]
    · have ht2 : (c (x + 1)).1 ≠ t := by
        intro h; apply ht; rw [hbF]; exact h
      have hblk : ¬ (IsBlock M (c x) (c (x + 1)) ∧ (c x).1 = t) := fun h => hnb h.1
      have hend : ¬ (endEdge M (c x) (c (x + 1)) ∧ (c x).1 = t) := fun h => ht h.2
      rw [if_neg ht, if_neg ht2, if_neg hblk, if_neg hend, if_neg hLW, if_neg hWC]
  · have hnb : ¬ IsBlock M (c x) (c (x + 1)) := fun h => IsBlock_not_QEnd M _ _ h hq
    have hnw : ¬ IsWire M (c x) (c (x + 1)) := fun h => IsWire_not_QEnd M _ _ h hq
    have hnp : ¬ IsPEnd M (c x) (c (x + 1)) := fun h => IsPEnd_not_QEnd M _ _ h hq
    have hbF : (c x).1 = (c (x + 1)).1 := by
      apply Fin.ext; have := hq.1; have := hq.2.1; omega
    have hLW : ¬ LeftWire M k c t x := fun h => hnw h.1
    have hWC : ¬ WireCut M k c t x := fun h => hnw h.1
    by_cases ht : (c x).1 = t
    · have ht2 : (c (x + 1)).1 = t := by rw [← hbF]; exact ht
      have hblk : ¬ (IsBlock M (c x) (c (x + 1)) ∧ (c x).1 = t) := fun h => hnb h.1
      have hend : endEdge M (c x) (c (x + 1)) ∧ (c x).1 = t := ⟨Or.inr hq, ht⟩
      rw [if_pos ht, if_pos ht2, if_neg hblk, if_pos hend, if_neg hLW, if_neg hWC]
    · have ht2 : (c (x + 1)).1 ≠ t := by
        intro h; apply ht; rw [hbF]; exact h
      have hblk : ¬ (IsBlock M (c x) (c (x + 1)) ∧ (c x).1 = t) := fun h => hnb h.1
      have hend : ¬ (endEdge M (c x) (c (x + 1)) ∧ (c x).1 = t) := fun h => ht h.2
      rw [if_neg ht, if_neg ht2, if_neg hblk, if_neg hend, if_neg hLW, if_neg hWC]

end Cyc
end XLadder

namespace XLadder

lemma sum_ite_one {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    (∑ x ∈ s, (if P x then (1 : ℕ) else 0)) = (s.filter P).card := by
  rw [← Finset.sum_filter]
  simp [Finset.sum_const, nsmul_eq_mul]

lemma sum_ite_two {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    (∑ x ∈ s, (if P x then (2 : ℕ) else 0)) = 2 * (s.filter P).card := by
  rw [← Finset.sum_filter]
  simp [Finset.sum_const, nsmul_eq_mul]
  ring

namespace Cyc

variable {M k : ℕ} [NeZero k] {c : ZMod k → V M}

lemma block_incidence_identity (hc : Cyc M k c) (t : Fin M) :
    2 * pCount M k c t = 2 * mCount M k c t + 2 * eCount M k c t
      + lwCount M k c t + cutCount M k c t := by
  classical
  let F : ZMod k → ℕ := fun x => if (c x).1 = t then 1 else 0
  let Tb : ZMod k → ℕ := fun x =>
    if IsBlock M (c x) (c (x + 1)) ∧ (c x).1 = t then 2 else 0
  let Te : ZMod k → ℕ := fun x =>
    if endEdge M (c x) (c (x + 1)) ∧ (c x).1 = t then 2 else 0
  let TL : ZMod k → ℕ := fun x => if LeftWire M k c t x then 1 else 0
  let TW : ZMod k → ℕ := fun x => if WireCut M k c t x then 1 else 0
  have hpoint : ∀ x : ZMod k, F x + F (x + 1) = Tb x + Te x + TL x + TW x := by
    intro x
    exact incidence_pointwise hc t x
  have hsum := Finset.sum_congr
    (s₁ := (Finset.univ : Finset (ZMod k))) (s₂ := (Finset.univ : Finset (ZMod k)))
    (f := fun x => F x + F (x + 1)) (g := fun x => Tb x + Te x + TL x + TW x) rfl
    (fun x _ => hpoint x)
  have hL : (∑ x : ZMod k, (F x + F (x + 1))) = 2 * pCount M k c t := by
    rw [Finset.sum_add_distrib]
    have hshift : (∑ x : ZMod k, F (x + 1)) = ∑ x : ZMod k, F x := by
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod k)) F
    rw [hshift]
    have hF : (∑ x : ZMod k, F x) = pCount M k c t := by
      unfold F pCount
      exact sum_ite_one Finset.univ (fun x : ZMod k => (c x).1 = t)
    rw [hF]
    ring
  have hR : (∑ x : ZMod k, (Tb x + Te x + TL x + TW x))
      = 2 * mCount M k c t + 2 * eCount M k c t + lwCount M k c t + cutCount M k c t := by
    simp only [Finset.sum_add_distrib]
    have hTb : (∑ x : ZMod k, Tb x) = 2 * mCount M k c t := by
      unfold Tb mCount
      exact sum_ite_two Finset.univ (fun x : ZMod k =>
        IsBlock M (c x) (c (x + 1)) ∧ (c x).1 = t)
    have hTe : (∑ x : ZMod k, Te x) = 2 * eCount M k c t := by
      unfold Te eCount
      exact sum_ite_two Finset.univ (fun x : ZMod k =>
        endEdge M (c x) (c (x + 1)) ∧ (c x).1 = t)
    have hTL : (∑ x : ZMod k, TL x) = lwCount M k c t := by
      unfold TL lwCount
      exact sum_ite_one Finset.univ (fun x : ZMod k => LeftWire M k c t x)
    have hTW : (∑ x : ZMod k, TW x) = cutCount M k c t := by
      unfold TW cutCount
      exact sum_ite_one Finset.univ (fun x : ZMod k => WireCut M k c t x)
    rw [hTb, hTe, hTL, hTW]
  rw [hL, hR] at hsum
  exact hsum

lemma pCount_le_four (hc : Cyc M k c) (t : Fin M) : pCount M k c t ≤ 4 := by
  classical
  let S : Finset (ZMod k) := Finset.univ.filter (fun x => (c x).1 = t)
  have hS : S.card = pCount M k c t := rfl
  have hinj : Set.InjOn (fun x => (c x).2) (S : Set (ZMod k)) := by
    intro x hx y hy hxy
    have hxS : x ∈ S := hx
    have hyS : y ∈ S := hy
    have hx1 : (c x).1 = t := (Finset.mem_filter.mp hxS).2
    have hy1 : (c y).1 = t := (Finset.mem_filter.mp hyS).2
    apply hc.inj
    exact Prod.ext (by rw [hx1, hy1]) hxy
  have hcard : (S.image (fun x => (c x).2)).card = S.card :=
    Finset.card_image_of_injOn hinj
  have hsub : S.image (fun x => (c x).2) ⊆ (Finset.univ : Finset (Fin 4)) := by
    intro a _; simp
  calc pCount M k c t = S.card := hS.symm
    _ = (S.image (fun x => (c x).2)).card := hcard.symm
    _ ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_le_card hsub
    _ = 4 := by simp

end Cyc
end XLadder

namespace XLadder

def pcCount (M k : ℕ) [NeZero k] (c : ZMod k → V M) (t : Fin M) : ℕ :=
  (Finset.univ.filter (fun x : ZMod k => (c x).1 = t ∧ (c x).2.val < 2)).card

def qcCount (M k : ℕ) [NeZero k] (c : ZMod k → V M) (t : Fin M) : ℕ :=
  (Finset.univ.filter (fun x : ZMod k => (c x).1 = t ∧ 2 ≤ (c x).2.val)).card

def pEndCount (M k : ℕ) [NeZero k] (c : ZMod k → V M) (t : Fin M) : ℕ :=
  (Finset.univ.filter (fun x : ZMod k => IsPEnd M (c x) (c (x + 1)) ∧ (c x).1 = t)).card

def qEndCount (M k : ℕ) [NeZero k] (c : ZMod k → V M) (t : Fin M) : ℕ :=
  (Finset.univ.filter (fun x : ZMod k => IsQEnd M (c x) (c (x + 1)) ∧ (c x).1 = t)).card

namespace Cyc

variable {M k : ℕ} [NeZero k] {c : ZMod k → V M}

lemma qc_incidence_pointwise (hc : Cyc M k c) (t : Fin M) (x : ZMod k) :
    (if (c x).1 = t ∧ 2 ≤ (c x).2.val then (1 : ℕ) else 0)
      + (if (c (x + 1)).1 = t ∧ 2 ≤ (c (x + 1)).2.val then 1 else 0)
    = (if IsBlock M (c x) (c (x + 1)) ∧ (c x).1 = t then 1 else 0)
      + (if IsQEnd M (c x) (c (x + 1)) ∧ (c x).1 = t then 2 else 0)
      + (if WireCut M k c t x then 1 else 0) := by
  classical
  have hadj := hc.adj x
  rcases hadj.category with hb | hw | hp | hq
  · have hnw : ¬ IsWire M (c x) (c (x + 1)) := IsBlock_not_Wire M _ _ hb
    have hnp : ¬ IsPEnd M (c x) (c (x + 1)) := IsBlock_not_PEnd M _ _ hb
    have hnq : ¬ IsQEnd M (c x) (c (x + 1)) := IsBlock_not_QEnd M _ _ hb
    have hbF : (c x).1 = (c (x + 1)).1 := Fin.ext hb.1
    have hWC : ¬ WireCut M k c t x := fun h => hnw h.1
    rcases hb.2 with hpq | hqp
    · -- u p, v q
      have huq : ¬ 2 ≤ (c x).2.val := by omega
      have hvq : 2 ≤ (c (x + 1)).2.val := hpq.2
      by_cases ht : (c x).1 = t
      · have ht2 : (c (x + 1)).1 = t := by rw [← hbF]; exact ht
        have hblk : IsBlock M (c x) (c (x + 1)) ∧ (c x).1 = t := ⟨hb, ht⟩
        have hqend : ¬ (IsQEnd M (c x) (c (x + 1)) ∧ (c x).1 = t) := fun h => hnq h.1
        rw [if_neg (by omega : ¬ ((c x).1 = t ∧ 2 ≤ (c x).2.val)),
            if_pos ⟨ht2, hvq⟩, if_pos hblk, if_neg hqend, if_neg hWC]
      · have ht2 : (c (x + 1)).1 ≠ t := by
          intro h; apply ht; rw [hbF]; exact h
        have hblk : ¬ (IsBlock M (c x) (c (x + 1)) ∧ (c x).1 = t) := fun h => ht h.2
        have hqend : ¬ (IsQEnd M (c x) (c (x + 1)) ∧ (c x).1 = t) := fun h => hnq h.1
        rw [if_neg (by omega : ¬ ((c x).1 = t ∧ 2 ≤ (c x).2.val)),
            if_neg (by omega : ¬ ((c (x + 1)).1 = t ∧ 2 ≤ (c (x + 1)).2.val)),
            if_neg hblk, if_neg hqend, if_neg hWC]
    · -- u q, v p
      have huq : 2 ≤ (c x).2.val := hqp.2
      have hvq : ¬ 2 ≤ (c (x + 1)).2.val := by omega
      by_cases ht : (c x).1 = t
      · have ht2 : (c (x + 1)).1 = t := by rw [← hbF]; exact ht
        have hblk : IsBlock M (c x) (c (x + 1)) ∧ (c x).1 = t := ⟨hb, ht⟩
        have hqend : ¬ (IsQEnd M (c x) (c (x + 1)) ∧ (c x).1 = t) := fun h => hnq h.1
        rw [if_pos ⟨ht, huq⟩, if_neg (by omega : ¬ ((c (x + 1)).1 = t ∧ 2 ≤ (c (x + 1)).2.val)),
            if_pos hblk, if_neg hqend, if_neg hWC]
      · have ht2 : (c (x + 1)).1 ≠ t := by
          intro h; apply ht; rw [hbF]; exact h
        have hblk : ¬ (IsBlock M (c x) (c (x + 1)) ∧ (c x).1 = t) := fun h => ht h.2
        have hqend : ¬ (IsQEnd M (c x) (c (x + 1)) ∧ (c x).1 = t) := fun h => hnq h.1
        rw [if_neg (by omega : ¬ ((c x).1 = t ∧ 2 ≤ (c x).2.val)),
            if_neg (by omega : ¬ ((c (x + 1)).1 = t ∧ 2 ≤ (c (x + 1)).2.val)),
            if_neg hblk, if_neg hqend, if_neg hWC]
  · have hnb : ¬ IsBlock M (c x) (c (x + 1)) := fun h => IsBlock_not_Wire M _ _ h hw
    have hnp : ¬ IsPEnd M (c x) (c (x + 1)) := IsWire_not_PEnd M _ _ hw
    have hnq : ¬ IsQEnd M (c x) (c (x + 1)) := IsWire_not_QEnd M _ _ hw
    have hw0 : IsWire M (c x) (c (x + 1)) := hw
    have hWCiff : WireCut M k c t x ↔
        (((c x).1.val = t.val ∧ (c (x + 1)).1.val = t.val + 1) ∨
         ((c (x + 1)).1.val = t.val ∧ (c x).1.val = t.val + 1)) := by
      unfold WireCut
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨hw0, h⟩
    have hnbv : ¬ (IsBlock M (c x) (c (x + 1)) ∧ (c x).1.val = t.val) := fun h => hnb h.1
    have hqendv : ¬ (IsQEnd M (c x) (c (x + 1)) ∧ (c x).1.val = t.val) := fun h => hnq h.1
    simp only [hWCiff]
    rcases hw with h1 | h1 | h1 | h1
    · rcases h1 with ⟨hu2, hv0, hstep⟩
      simp only [Fin.ext_iff]
      rw [if_neg hnbv, if_neg hqendv]
      split_ifs <;> omega
    · rcases h1 with ⟨hu3, hv1, hstep⟩
      simp only [Fin.ext_iff]
      rw [if_neg hnbv, if_neg hqendv]
      split_ifs <;> omega
    · rcases h1 with ⟨hv2, hu0, hstep⟩
      simp only [Fin.ext_iff]
      rw [if_neg hnbv, if_neg hqendv]
      split_ifs <;> omega
    · rcases h1 with ⟨hv3, hu1, hstep⟩
      simp only [Fin.ext_iff]
      rw [if_neg hnbv, if_neg hqendv]
      split_ifs <;> omega
  · have hnb : ¬ IsBlock M (c x) (c (x + 1)) := fun h => IsBlock_not_PEnd M _ _ h hp
    have hnw : ¬ IsWire M (c x) (c (x + 1)) := fun h => IsWire_not_PEnd M _ _ h hp
    have hnq : ¬ IsQEnd M (c x) (c (x + 1)) := fun h => IsPEnd_not_QEnd M _ _ hp h
    have huq : ¬ 2 ≤ (c x).2.val := by have := hp.2.2; omega
    have hvq : ¬ 2 ≤ (c (x + 1)).2.val := by have := hp.2.2; omega
    have hWC : ¬ WireCut M k c t x := fun h => hnw h.1
    have hnb' : ¬ (IsBlock M (c x) (c (x + 1)) ∧ (c x).1 = t) := fun h => hnb h.1
    have hqend : ¬ (IsQEnd M (c x) (c (x + 1)) ∧ (c x).1 = t) := fun h => hnq h.1
    rw [if_neg (fun h => huq h.2), if_neg (fun h => hvq h.2), if_neg hnb', if_neg hqend, if_neg hWC]
  · have hnb : ¬ IsBlock M (c x) (c (x + 1)) := fun h => IsBlock_not_QEnd M _ _ h hq
    have hnw : ¬ IsWire M (c x) (c (x + 1)) := fun h => IsWire_not_QEnd M _ _ h hq
    have hnp : ¬ IsPEnd M (c x) (c (x + 1)) := fun h => IsPEnd_not_QEnd M _ _ h hq
    have hbF : (c x).1 = (c (x + 1)).1 := by
      apply Fin.ext; have := hq.1; have := hq.2.1; omega
    have huq : 2 ≤ (c x).2.val := by have := hq.2.2; omega
    have hvq : 2 ≤ (c (x + 1)).2.val := by have := hq.2.2; omega
    have hWC : ¬ WireCut M k c t x := fun h => hnw h.1
    have hnb' : ¬ (IsBlock M (c x) (c (x + 1)) ∧ (c x).1 = t) := fun h => hnb h.1
    by_cases ht : (c x).1 = t
    · have ht2 : (c (x + 1)).1 = t := by rw [← hbF]; exact ht
      have hqend : IsQEnd M (c x) (c (x + 1)) ∧ (c x).1 = t := ⟨hq, ht⟩
      rw [if_pos ⟨ht, huq⟩, if_pos ⟨ht2, hvq⟩, if_neg hnb', if_pos hqend, if_neg hWC]
    · have ht2 : (c (x + 1)).1 ≠ t := by
        intro h; apply ht; rw [hbF]; exact h
      have hqend : ¬ (IsQEnd M (c x) (c (x + 1)) ∧ (c x).1 = t) := fun h => ht h.2
      rw [if_neg (fun h => ht h.1), if_neg (fun h => ht2 h.1), if_neg hnb', if_neg hqend, if_neg hWC]

end Cyc
end XLadder

namespace XLadder
namespace Cyc

variable {M k : ℕ} [NeZero k] {c : ZMod k → V M}

lemma qc_incidence_identity (hc : Cyc M k c) (t : Fin M) :
    2 * qcCount M k c t = mCount M k c t + 2 * qEndCount M k c t + cutCount M k c t := by
  classical
  let F : ZMod k → ℕ := fun x => if (c x).1 = t ∧ 2 ≤ (c x).2.val then 1 else 0
  let Tb : ZMod k → ℕ := fun x =>
    if IsBlock M (c x) (c (x + 1)) ∧ (c x).1 = t then 1 else 0
  let Tq : ZMod k → ℕ := fun x =>
    if IsQEnd M (c x) (c (x + 1)) ∧ (c x).1 = t then 2 else 0
  let TW : ZMod k → ℕ := fun x => if WireCut M k c t x then 1 else 0
  have hpoint : ∀ x : ZMod k, F x + F (x + 1) = Tb x + Tq x + TW x := by
    intro x; exact qc_incidence_pointwise hc t x
  have hsum := Finset.sum_congr
    (s₁ := (Finset.univ : Finset (ZMod k))) (s₂ := (Finset.univ : Finset (ZMod k)))
    (f := fun x => F x + F (x + 1)) (g := fun x => Tb x + Tq x + TW x) rfl
    (fun x _ => hpoint x)
  have hL : (∑ x : ZMod k, (F x + F (x + 1))) = 2 * qcCount M k c t := by
    rw [Finset.sum_add_distrib]
    have hshift : (∑ x : ZMod k, F (x + 1)) = ∑ x : ZMod k, F x := by
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod k)) F
    rw [hshift]
    have hF : (∑ x : ZMod k, F x) = qcCount M k c t := by
      unfold F qcCount
      exact sum_ite_one Finset.univ (fun x : ZMod k => (c x).1 = t ∧ 2 ≤ (c x).2.val)
    rw [hF]; ring
  have hR : (∑ x : ZMod k, (Tb x + Tq x + TW x))
      = mCount M k c t + 2 * qEndCount M k c t + cutCount M k c t := by
    simp only [Finset.sum_add_distrib]
    have hTb : (∑ x : ZMod k, Tb x) = mCount M k c t := by
      unfold Tb mCount
      exact sum_ite_one Finset.univ (fun x : ZMod k =>
        IsBlock M (c x) (c (x + 1)) ∧ (c x).1 = t)
    have hTq : (∑ x : ZMod k, Tq x) = 2 * qEndCount M k c t := by
      unfold Tq qEndCount
      exact sum_ite_two Finset.univ (fun x : ZMod k =>
        IsQEnd M (c x) (c (x + 1)) ∧ (c x).1 = t)
    have hTW : (∑ x : ZMod k, TW x) = cutCount M k c t := by
      unfold TW cutCount
      exact sum_ite_one Finset.univ (fun x : ZMod k => WireCut M k c t x)
    rw [hTb, hTq, hTW]
  rw [hL, hR] at hsum
  exact hsum

lemma pCount_split (hc : Cyc M k c) (t : Fin M) :
    pCount M k c t = pcCount M k c t + qcCount M k c t := by
  classical
  let A : ZMod k → ℕ := fun x => if (c x).1 = t then 1 else 0
  let B : ZMod k → ℕ := fun x => if (c x).1 = t ∧ (c x).2.val < 2 then 1 else 0
  let C : ZMod k → ℕ := fun x => if (c x).1 = t ∧ 2 ≤ (c x).2.val then 1 else 0
  have hpoint : ∀ x : ZMod k, A x = B x + C x := by
    intro x
    dsimp only [A, B, C]
    by_cases hb : (c x).1 = t
    · by_cases hl : (c x).2.val < 2
      · have hc2 : ¬ 2 ≤ (c x).2.val := by omega
        rw [if_pos hb, if_pos ⟨hb, hl⟩, if_neg (fun h => hc2 h.2)]
      · have hc2 : 2 ≤ (c x).2.val := by omega
        rw [if_pos hb, if_neg (fun h => hl h.2), if_pos ⟨hb, hc2⟩]
    · rw [if_neg hb, if_neg (fun h => hb h.1), if_neg (fun h => hb h.1)]
  have hsum := Finset.sum_congr
    (s₁ := (Finset.univ : Finset (ZMod k))) (s₂ := (Finset.univ : Finset (ZMod k)))
    (f := A) (g := fun x => B x + C x) rfl (fun x _ => hpoint x)
  rw [Finset.sum_add_distrib] at hsum
  have hA : (∑ x : ZMod k, A x) = pCount M k c t := by
    unfold A pCount; exact sum_ite_one Finset.univ (fun x : ZMod k => (c x).1 = t)
  have hB : (∑ x : ZMod k, B x) = pcCount M k c t := by
    unfold B pcCount; exact sum_ite_one Finset.univ (fun x : ZMod k => (c x).1 = t ∧ (c x).2.val < 2)
  have hC : (∑ x : ZMod k, C x) = qcCount M k c t := by
    unfold C qcCount; exact sum_ite_one Finset.univ (fun x : ZMod k => (c x).1 = t ∧ 2 ≤ (c x).2.val)
  rw [hA, hB, hC] at hsum
  exact hsum

lemma eCount_split (hc : Cyc M k c) (t : Fin M) :
    eCount M k c t = pEndCount M k c t + qEndCount M k c t := by
  classical
  let A : ZMod k → ℕ := fun x => if endEdge M (c x) (c (x + 1)) ∧ (c x).1 = t then 1 else 0
  let B : ZMod k → ℕ := fun x => if IsPEnd M (c x) (c (x + 1)) ∧ (c x).1 = t then 1 else 0
  let C : ZMod k → ℕ := fun x => if IsQEnd M (c x) (c (x + 1)) ∧ (c x).1 = t then 1 else 0
  have hpoint : ∀ x : ZMod k, A x = B x + C x := by
    intro x
    dsimp only [A, B, C]
    by_cases hp : IsPEnd M (c x) (c (x + 1))
    · have hnq : ¬ IsQEnd M (c x) (c (x + 1)) := fun h => IsPEnd_not_QEnd M _ _ hp h
      by_cases ht : (c x).1 = t
      · rw [if_pos ⟨Or.inl hp, ht⟩, if_pos ⟨hp, ht⟩, if_neg (fun h => hnq h.1)]
      · rw [if_neg (fun h => ht h.2), if_neg (fun h => ht h.2), if_neg (fun h => ht h.2)]
    · by_cases hq : IsQEnd M (c x) (c (x + 1))
      · by_cases ht : (c x).1 = t
        · rw [if_pos ⟨Or.inr hq, ht⟩, if_neg (fun h => hp h.1), if_pos ⟨hq, ht⟩]
        · rw [if_neg (fun h => ht h.2), if_neg (fun h => ht h.2), if_neg (fun h => ht h.2)]
      · have hne : ¬ endEdge M (c x) (c (x + 1)) := by
          intro h; rcases h with h | h; exact hp h; exact hq h
        by_cases ht : (c x).1 = t
        · rw [if_neg (fun h => hne h.1), if_neg (fun h => hp h.1), if_neg (fun h => hq h.1)]
        · rw [if_neg (fun h => hne h.1), if_neg (fun h => hp h.1), if_neg (fun h => hq h.1)]
  have hsum := Finset.sum_congr
    (s₁ := (Finset.univ : Finset (ZMod k))) (s₂ := (Finset.univ : Finset (ZMod k)))
    (f := A) (g := fun x => B x + C x) rfl (fun x _ => hpoint x)
  rw [Finset.sum_add_distrib] at hsum
  have hA : (∑ x : ZMod k, A x) = eCount M k c t := by
    unfold A eCount; exact sum_ite_one Finset.univ (fun x : ZMod k =>
      endEdge M (c x) (c (x + 1)) ∧ (c x).1 = t)
  have hB : (∑ x : ZMod k, B x) = pEndCount M k c t := by
    unfold B pEndCount; exact sum_ite_one Finset.univ (fun x : ZMod k =>
      IsPEnd M (c x) (c (x + 1)) ∧ (c x).1 = t)
  have hC : (∑ x : ZMod k, C x) = qEndCount M k c t := by
    unfold C qEndCount; exact sum_ite_one Finset.univ (fun x : ZMod k =>
      IsQEnd M (c x) (c (x + 1)) ∧ (c x).1 = t)
  rw [hA, hB, hC] at hsum
  exact hsum

lemma pc_incidence_identity (hc : Cyc M k c) (t : Fin M) :
    2 * pcCount M k c t = mCount M k c t + 2 * pEndCount M k c t + lwCount M k c t := by
  have htot := hc.block_incidence_identity t
  have hq := hc.qc_incidence_identity t
  have hps := hc.pCount_split t
  have hes := hc.eCount_split t
  omega

end Cyc
end XLadder

namespace XLadder

abbrev Visited (M k : ℕ) (c : ZMod k → V M) (t : Fin M) : Prop :=
  ∃ x : ZMod k, (c x).1.val = t.val

namespace Cyc

variable {M k : ℕ} [NeZero k] {c : ZMod k → V M}

lemma lwCount_eq_cutCount_pred (hc : Cyc M k c) (t : Fin M) (h : t.val ≠ 0) :
    lwCount M k c t = cutCount M k c ⟨t.val - 1, by have := t.isLt; omega⟩ := by
  classical
  let tp : Fin M := ⟨t.val - 1, by have := t.isLt; omega⟩
  have htp : tp.val = t.val - 1 := rfl
  unfold lwCount cutCount
  congr 1
  apply Finset.filter_congr
  intro x _
  unfold LeftWire WireCut
  constructor
  · rintro ⟨hw, hp | hp⟩
    · exact ⟨hw, Or.inl ⟨by omega, by omega⟩⟩
    · exact ⟨hw, Or.inr ⟨by omega, by omega⟩⟩
  · rintro ⟨hw, hp | hp⟩
    · exact ⟨hw, Or.inl ⟨by omega, by omega⟩⟩
    · exact ⟨hw, Or.inr ⟨by omega, by omega⟩⟩

lemma lwCount_eq_zero_of_val_zero (hc : Cyc M k c) (t : Fin M) (h : t.val = 0) :
    lwCount M k c t = 0 := by
  classical
  unfold lwCount
  have hempty : (Finset.univ.filter (fun x : ZMod k => LeftWire M k c t x)) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro x _ hx
    rcases hx with ⟨_, hp | hp⟩ <;> omega
  rw [hempty]; simp

lemma exists_vertex_block_val_of_cutCount_pos (hc : Cyc M k c) (t : Fin M)
    (hpos : 0 < cutCount M k c t) :
    ∃ x : ZMod k, (c x).1.val = t.val + 1 := by
  classical
  unfold cutCount at hpos
  rw [Finset.card_pos] at hpos
  rcases hpos with ⟨x, hx⟩
  have hxw : WireCut M k c t x := (Finset.mem_filter.mp hx).2
  rcases hxw with ⟨hw, hp | hp⟩
  · rcases hp with ⟨hu, hv⟩
    exact ⟨x + 1, hv⟩
  · rcases hp with ⟨hv, hu⟩
    exact ⟨x, hu⟩

lemma visited_interval (hc : Cyc M k c) :
    ∃ i j : Fin M,
      Visited M k c i ∧ Visited M k c j ∧
      (∀ x : ZMod k, i.val ≤ (c x).1.val ∧ (c x).1.val ≤ j.val) ∧
      (∀ t : Fin M, i.val ≤ t.val → t.val ≤ j.val → Visited M k c t) := by
  classical
  let S : Finset (Fin M) := Finset.univ.image (fun x : ZMod k => (c x).1)
  have hne : S.Nonempty := by
    refine ⟨(c 0).1, ?_⟩
    simp [S]
  let i : Fin M := S.min' hne
  let j : Fin M := S.max' hne
  have himem : i ∈ S := Finset.min'_mem S hne
  have hjmem : j ∈ S := Finset.max'_mem S hne
  have hivi : Visited M k c i := by
    rcases Finset.mem_image.mp himem with ⟨x, _, hx⟩
    exact ⟨x, by rw [hx]⟩
  have hivj : Visited M k c j := by
    rcases Finset.mem_image.mp hjmem with ⟨x, _, hx⟩
    exact ⟨x, by rw [hx]⟩
  have hbounds : ∀ x : ZMod k, i.val ≤ (c x).1.val ∧ (c x).1.val ≤ j.val := by
    intro x
    have hxS : (c x).1 ∈ S := by simp [S]
    have h1 : i ≤ (c x).1 := Finset.min'_le S (c x).1 hxS
    have h2 : (c x).1 ≤ j := Finset.le_max' S (c x).1 hxS
    exact ⟨Fin.le_def.mp h1, Fin.le_def.mp h2⟩
  refine ⟨i, j, hivi, hivj, hbounds, ?_⟩
  intro t hit htj
  by_cases hti : t.val = i.val
  · have : t = i := Fin.ext hti
    rw [this]; exact hivi
  · by_cases htj_eq : t.val = j.val
    · have : t = j := Fin.ext htj_eq
      rw [this]; exact hivj
    · have hlt_i : i.val < t.val := by omega
      have hlt_j : t.val < j.val := by omega
      let tp : Fin M := ⟨t.val - 1, by have := t.isLt; omega⟩
      have htp : tp.val = t.val - 1 := rfl
      have hpos_i : ∃ x : ZMod k, (c x).1.val ≤ tp.val := by
        rcases hivi with ⟨x, hx⟩
        exact ⟨x, by omega⟩
      have hpos_j : ∃ y : ZMod k, tp.val < (c y).1.val := by
        rcases hivj with ⟨y, hy⟩
        exact ⟨y, by omega⟩
      have hcut2 : cutCount M k c tp = 2 := hc.cutCount_eq_two_of_both_sides tp hpos_i hpos_j
      have hpos : 0 < cutCount M k c tp := by omega
      rcases hc.exists_vertex_block_val_of_cutCount_pos tp hpos with ⟨x, hx⟩
      exact ⟨x, by omega⟩

end Cyc
end XLadder

namespace XLadder
namespace Cyc

variable {M k : ℕ} [NeZero k] {c : ZMod k → V M}

lemma qcCount_le_two (hc : Cyc M k c) (t : Fin M) : qcCount M k c t ≤ 2 := by
  classical
  let S : Finset (ZMod k) := Finset.univ.filter (fun x => (c x).1 = t ∧ 2 ≤ (c x).2.val)
  have hS : S.card = qcCount M k c t := rfl
  have hinj : Set.InjOn (fun x => (c x).2) (S : Set (ZMod k)) := by
    intro x hx y hy hxy
    have hxS : x ∈ S := hx
    have hyS : y ∈ S := hy
    have hx1 : (c x).1 = t := (Finset.mem_filter.mp hxS).2.1
    have hy1 : (c y).1 = t := (Finset.mem_filter.mp hyS).2.1
    apply hc.inj
    exact Prod.ext (by rw [hx1, hy1]) hxy
  have hcard : (S.image (fun x => (c x).2)).card = S.card :=
    Finset.card_image_of_injOn hinj
  have hsub : S.image (fun x => (c x).2) ⊆
      ({(⟨2, by omega⟩ : Fin 4), (⟨3, by omega⟩ : Fin 4)} : Finset (Fin 4)) := by
    intro a ha
    rw [Finset.mem_image] at ha
    rcases ha with ⟨x, hxS, rfl⟩
    have hloc := (Finset.mem_filter.mp hxS).2.2
    have hlt : (c x).2.val < 4 := (c x).2.isLt
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases (by omega : (c x).2.val = 2 ∨ (c x).2.val = 3) with h2 | h3
    · left; exact Fin.ext h2
    · right; exact Fin.ext h3
  calc qcCount M k c t = S.card := hS.symm
    _ = (S.image (fun x => (c x).2)).card := hcard.symm
    _ ≤ ({(⟨2, by omega⟩ : Fin 4), (⟨3, by omega⟩ : Fin 4)} : Finset (Fin 4)).card :=
      Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

lemma pcCount_le_two (hc : Cyc M k c) (t : Fin M) : pcCount M k c t ≤ 2 := by
  classical
  let S : Finset (ZMod k) := Finset.univ.filter (fun x => (c x).1 = t ∧ (c x).2.val < 2)
  have hS : S.card = pcCount M k c t := rfl
  have hinj : Set.InjOn (fun x => (c x).2) (S : Set (ZMod k)) := by
    intro x hx y hy hxy
    have hxS : x ∈ S := hx
    have hyS : y ∈ S := hy
    have hx1 : (c x).1 = t := (Finset.mem_filter.mp hxS).2.1
    have hy1 : (c y).1 = t := (Finset.mem_filter.mp hyS).2.1
    apply hc.inj
    exact Prod.ext (by rw [hx1, hy1]) hxy
  have hcard : (S.image (fun x => (c x).2)).card = S.card :=
    Finset.card_image_of_injOn hinj
  have hsub : S.image (fun x => (c x).2) ⊆
      ({(⟨0, by omega⟩ : Fin 4), (⟨1, by omega⟩ : Fin 4)} : Finset (Fin 4)) := by
    intro a ha
    rw [Finset.mem_image] at ha
    rcases ha with ⟨x, hxS, rfl⟩
    have hloc := (Finset.mem_filter.mp hxS).2.2
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases (by omega : (c x).2.val = 0 ∨ (c x).2.val = 1) with h0 | h1
    · left; exact Fin.ext h0
    · right; exact Fin.ext h1
  calc pcCount M k c t = S.card := hS.symm
    _ = (S.image (fun x => (c x).2)).card := hcard.symm
    _ ≤ ({(⟨0, by omega⟩ : Fin 4), (⟨1, by omega⟩ : Fin 4)} : Finset (Fin 4)).card :=
      Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

lemma wireCut_right_spec (hc : Cyc M k c) (t : Fin M) {x : ZMod k}
    (hx : WireCut M k c t x) :
    (rightEndpoint M k c t x).1.val = t.val + 1 ∧
    ((rightEndpoint M k c t x).2.val = 0 ∨ (rightEndpoint M k c t x).2.val = 1) := by
  have sx := wireCut_left_spec (c := c) (t := t) hx
  let a : Fin 4 := (leftEndpoint M k c t x).2
  have ha : a.val = 2 ∨ a.val = 3 := sx.2.1
  have hvx : leftEndpoint M k c t x = (t, a) := Prod.ext sx.1 rfl
  have hadj : Adj M (t, a) (rightEndpoint M k c t x) := by
    rw [← hvx]; exact endpoints_adj hc t x
  have hloc := adj_right_of_q M t a ha (rightEndpoint M k c t x) sx.2.2 hadj
  refine ⟨sx.2.2, ?_⟩
  omega

lemma wireCut_right_val_eq (hc : Cyc M k c) (t : Fin M) {x : ZMod k}
    (hx : WireCut M k c t x) :
    (rightEndpoint M k c t x).2.val = (leftEndpoint M k c t x).2.val - 2 := by
  have sx := wireCut_left_spec (c := c) (t := t) hx
  let a : Fin 4 := (leftEndpoint M k c t x).2
  have ha : a.val = 2 ∨ a.val = 3 := sx.2.1
  have hvx : leftEndpoint M k c t x = (t, a) := Prod.ext sx.1 rfl
  have hadj : Adj M (t, a) (rightEndpoint M k c t x) := by
    rw [← hvx]; exact endpoints_adj hc t x
  exact adj_right_of_q M t a ha (rightEndpoint M k c t x) sx.2.2 hadj

lemma two_le_qcCount_of_cutCount_eq_two (hc : Cyc M k c) (t : Fin M)
    (hcut : cutCount M k c t = 2) : 2 ≤ qcCount M k c t := by
  classical
  let S : Finset (ZMod k) := Finset.univ.filter (fun x => WireCut M k c t x)
  have hS : S.card = 2 := hcut
  rcases Finset.card_eq_two.mp hS with ⟨x, y, hxy, hSxy⟩
  have hxS : x ∈ S := by rw [hSxy]; simp
  have hyS : y ∈ S := by rw [hSxy]; simp
  have hxw : WireCut M k c t x := (Finset.mem_filter.mp hxS).2
  have hyw : WireCut M k c t y := (Finset.mem_filter.mp hyS).2
  have sx := wireCut_left_spec (c := c) (t := t) hxw
  have sy := wireCut_left_spec (c := c) (t := t) hyw
  have hex_x : ∃ z : ZMod k, c z = leftEndpoint M k c t x := by
    rcases leftEndpoint_pair M k c t x with ⟨h, _⟩ | ⟨h, _⟩
    · exact ⟨x, h.symm⟩
    · exact ⟨x + 1, h.symm⟩
  have hex_y : ∃ z : ZMod k, c z = leftEndpoint M k c t y := by
    rcases leftEndpoint_pair M k c t y with ⟨h, _⟩ | ⟨h, _⟩
    · exact ⟨y, h.symm⟩
    · exact ⟨y + 1, h.symm⟩
  rcases hex_x with ⟨zx, hzx⟩
  rcases hex_y with ⟨zy, hzy⟩
  have hLne : leftEndpoint M k c t x ≠ leftEndpoint M k c t y := by
    intro h
    exact hxy (hc.wireCut_leftEndpoint_inj t hxw hyw h)
  have hzxne : zx ≠ zy := by
    intro h
    apply hLne
    rw [← hzx, ← hzy, h]
  have hzxF : zx ∈ Finset.univ.filter (fun z : ZMod k => (c z).1 = t ∧ 2 ≤ (c z).2.val) := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ zx, ?_⟩
    constructor
    · rw [hzx]; exact sx.1
    · rw [hzx]; omega
  have hzyF : zy ∈ Finset.univ.filter (fun z : ZMod k => (c z).1 = t ∧ 2 ≤ (c z).2.val) := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ zy, ?_⟩
    constructor
    · rw [hzy]; exact sy.1
    · rw [hzy]; omega
  have hsub : ({zx, zy} : Finset (ZMod k)) ⊆
      Finset.univ.filter (fun z : ZMod k => (c z).1 = t ∧ 2 ≤ (c z).2.val) := by
    intro a ha
    rw [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hzxF
    · exact hzyF
  have hpair : ({zx, zy} : Finset (ZMod k)).card = 2 := by
    rw [Finset.card_eq_two]
    exact ⟨zx, zy, hzxne, rfl⟩
  calc 2 = ({zx, zy} : Finset (ZMod k)).card := hpair.symm
    _ ≤ (Finset.univ.filter (fun z : ZMod k => (c z).1 = t ∧ 2 ≤ (c z).2.val)).card :=
      Finset.card_le_card hsub
    _ = qcCount M k c t := rfl

lemma two_le_pcCount_of_lwCount_eq_two (hc : Cyc M k c) (t : Fin M)
    (ht0 : t.val ≠ 0) (hlw : lwCount M k c t = 2) : 2 ≤ pcCount M k c t := by
  classical
  let tp : Fin M := ⟨t.val - 1, by have := t.isLt; omega⟩
  have htp : tp.val = t.val - 1 := rfl
  have htpadd : tp.val + 1 = t.val := by
    rw [htp]
    exact Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.pos_of_ne_zero ht0))
  have hcut : cutCount M k c tp = 2 := by
    rw [← hc.lwCount_eq_cutCount_pred t ht0]
    exact hlw
  let S : Finset (ZMod k) := Finset.univ.filter (fun x => WireCut M k c tp x)
  have hS : S.card = 2 := hcut
  rcases Finset.card_eq_two.mp hS with ⟨x, y, hxy, hSxy⟩
  have hxS : x ∈ S := by rw [hSxy]; simp
  have hyS : y ∈ S := by rw [hSxy]; simp
  have hxw : WireCut M k c tp x := (Finset.mem_filter.mp hxS).2
  have hyw : WireCut M k c tp y := (Finset.mem_filter.mp hyS).2
  have sx := wireCut_right_spec hc tp hxw
  have sy := wireCut_right_spec hc tp hyw
  have hLne : leftEndpoint M k c tp x ≠ leftEndpoint M k c tp y := by
    intro h
    exact hxy (hc.wireCut_leftEndpoint_inj tp hxw hyw h)
  have hex_x : ∃ z : ZMod k, c z = rightEndpoint M k c tp x := by
    rcases leftEndpoint_pair M k c tp x with ⟨_, h⟩ | ⟨_, h⟩
    · exact ⟨x + 1, h.symm⟩
    · exact ⟨x, h.symm⟩
  have hex_y : ∃ z : ZMod k, c z = rightEndpoint M k c tp y := by
    rcases leftEndpoint_pair M k c tp y with ⟨_, h⟩ | ⟨_, h⟩
    · exact ⟨y + 1, h.symm⟩
    · exact ⟨y, h.symm⟩
  rcases hex_x with ⟨zx, hzx⟩
  rcases hex_y with ⟨zy, hzy⟩
  have hLne_local : (leftEndpoint M k c tp x).2.val ≠ (leftEndpoint M k c tp y).2.val := by
    intro hl
    apply hLne
    have sxl := wireCut_left_spec (c := c) (t := tp) hxw
    have syl := wireCut_left_spec (c := c) (t := tp) hyw
    exact Prod.ext (by rw [sxl.1, syl.1]) (Fin.ext hl)
  have hRxne : rightEndpoint M k c tp x ≠ rightEndpoint M k c tp y := by
    intro h
    have hlocalR : (rightEndpoint M k c tp x).2.val = (rightEndpoint M k c tp y).2.val := by
      exact congrArg (fun v : V M => v.2.val) h
    have hvx := wireCut_right_val_eq hc tp hxw
    have hvy := wireCut_right_val_eq hc tp hyw
    rw [hvx, hvy] at hlocalR
    have sxl := wireCut_left_spec (c := c) (t := tp) hxw
    have syl := wireCut_left_spec (c := c) (t := tp) hyw
    rcases sxl.2.1 with hx2 | hx3 <;> rcases syl.2.1 with hy2 | hy3 <;> omega
  have hzxne : zx ≠ zy := by
    intro h
    apply hRxne
    rw [← hzx, ← hzy, h]
  have hzxF : zx ∈ Finset.univ.filter (fun z : ZMod k => (c z).1 = t ∧ (c z).2.val < 2) := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ zx, ?_⟩
    constructor
    · apply Fin.ext
      rw [hzx]
      have hb := sx.1
      rw [htpadd] at hb
      exact hb
    · rw [hzx]; rcases sx.2 with h | h <;> omega
  have hzyF : zy ∈ Finset.univ.filter (fun z : ZMod k => (c z).1 = t ∧ (c z).2.val < 2) := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ zy, ?_⟩
    constructor
    · apply Fin.ext
      rw [hzy]
      have hb := sy.1
      rw [htpadd] at hb
      exact hb
    · rw [hzy]; rcases sy.2 with h | h <;> omega
  have hsub : ({zx, zy} : Finset (ZMod k)) ⊆
      Finset.univ.filter (fun z : ZMod k => (c z).1 = t ∧ (c z).2.val < 2) := by
    intro a ha
    rw [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hzxF
    · exact hzyF
  have hpair : ({zx, zy} : Finset (ZMod k)).card = 2 := by
    rw [Finset.card_eq_two]
    exact ⟨zx, zy, hzxne, rfl⟩
  calc 2 = ({zx, zy} : Finset (ZMod k)).card := hpair.symm
    _ ≤ (Finset.univ.filter (fun z : ZMod k => (c z).1 = t ∧ (c z).2.val < 2)).card :=
      Finset.card_le_card hsub
    _ = pcCount M k c t := rfl

end Cyc
end XLadder

namespace XLadder
namespace Cyc

variable {M k : ℕ} [NeZero k] {c : ZMod k → V M}

lemma sum_pCount (hc : Cyc M k c) :
    (∑ t : Fin M, pCount M k c t) = k := by
  classical
  have hpt : ∀ t : Fin M, pCount M k c t =
      ∑ x : ZMod k, (if (c x).1 = t then (1 : ℕ) else 0) := by
    intro t
    unfold pCount
    exact (sum_ite_one Finset.univ (fun x : ZMod k => (c x).1 = t)).symm
  simp_rw [hpt]
  rw [Finset.sum_comm]
  have hinner : ∀ x : ZMod k,
      (∑ t : Fin M, (if (c x).1 = t then (1 : ℕ) else 0)) = 1 := by
    intro x
    rw [Finset.sum_eq_single (c x).1]
    · simp
    · intro b _ hb
      have hb' : (c x).1 ≠ b := fun h => hb h.symm
      simp [hb']
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  simpa using (ZMod.card k)

lemma sum_lw_eq_sum_cut (hc : Cyc M k c) (hM : 0 < M) :
    (∑ t : Fin M, lwCount M k c t) = ∑ t : Fin M, cutCount M k c t := by
  classical
  let T1 : Finset (Fin M) := Finset.univ.filter (fun t : Fin M => t.val ≠ 0)
  let T2 : Finset (Fin M) := Finset.univ.filter (fun t : Fin M => t.val + 1 < M)
  let last : Fin M := ⟨M - 1, by omega⟩
  have hlast_val : last.val = M - 1 := rfl
  have hcut_last : cutCount M k c last = 0 := by
    apply hc.cutCount_eq_zero_of_all_left
    intro x
    have := (c x).1.isLt
    omega
  have hlw_zero_out : ∀ t ∈ (Finset.univ : Finset (Fin M)), t ∉ T1 → lwCount M k c t = 0 := by
    intro t _ ht
    have htval : t.val = 0 := by
      simp [T1] at ht
      omega
    exact hc.lwCount_eq_zero_of_val_zero t htval
  have hcut_zero_out : ∀ t ∈ (Finset.univ : Finset (Fin M)), t ∉ T2 → cutCount M k c t = 0 := by
    intro t _ ht
    have htval : ¬ (t.val + 1 < M) := by simpa [T2] using ht
    have htlast : t.val = M - 1 := by have := t.isLt; omega
    have ht : t = last := Fin.ext (by rw [hlast_val]; exact htlast)
    rw [ht]; exact hcut_last
  have hsum1 : (∑ t ∈ T1, lwCount M k c t) = ∑ t : Fin M, lwCount M k c t := by
    apply Finset.sum_subset (Finset.subset_univ T1)
    intro t _ ht
    exact hlw_zero_out t (Finset.mem_univ t) ht
  have hsum2 : (∑ t ∈ T2, cutCount M k c t) = ∑ t : Fin M, cutCount M k c t := by
    apply Finset.sum_subset (Finset.subset_univ T2)
    intro t _ ht
    exact hcut_zero_out t (Finset.mem_univ t) ht
  have hbij : (∑ t ∈ T1, lwCount M k c t) = ∑ s ∈ T2, cutCount M k c s := by
    refine Finset.sum_bij
      (fun (t : Fin M) (ht : t ∈ T1) =>
        (⟨t.val - 1, by
          have htne : t.val ≠ 0 := by simpa [T1] using ht
          have hlt : t.val < M := t.isLt
          omega⟩ : Fin M))
      ?_ ?_ ?_ ?_
    · intro t ht
      simp only [T2, Finset.mem_filter, Finset.mem_univ, true_and]
      have htne : t.val ≠ 0 := by simpa [T1] using ht
      have hlt := t.isLt
      omega
    · intro a ha b hb hab
      apply Fin.ext
      have hane : a.val ≠ 0 := by simpa [T1] using ha
      have hbne : b.val ≠ 0 := by simpa [T1] using hb
      have hv := congrArg Fin.val hab
      dsimp at hv
      omega
    · intro s hs
      have hslt : s.val + 1 < M := by simpa [T2] using hs
      refine ⟨⟨s.val + 1, hslt⟩, ?_, ?_⟩
      · simp only [T1, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · apply Fin.ext
        simp
    · intro t ht
      have htne : t.val ≠ 0 := by simpa [T1] using ht
      exact hc.lwCount_eq_cutCount_pred t htne
  rw [← hsum1, ← hsum2]
  exact hbij

lemma sum_block_identity (hc : Cyc M k c) (hM : 0 < M) :
    2 * (∑ t : Fin M, pCount M k c t)
      = 2 * (∑ t : Fin M, mCount M k c t) + 2 * (∑ t : Fin M, eCount M k c t)
        + (∑ t : Fin M, lwCount M k c t) + (∑ t : Fin M, cutCount M k c t) := by
  have h := Finset.sum_congr
    (s₁ := (Finset.univ : Finset (Fin M))) (s₂ := (Finset.univ : Finset (Fin M)))
    (f := fun t : Fin M => 2 * pCount M k c t)
    (g := fun t : Fin M => 2 * mCount M k c t + 2 * eCount M k c t
      + lwCount M k c t + cutCount M k c t)
    rfl (fun t _ => hc.block_incidence_identity t)
  rw [← Finset.mul_sum] at h
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  exact h

lemma cycle_length_formula (hc : Cyc M k c) (hM : 0 < M) :
    k = (∑ t : Fin M, mCount M k c t) + (∑ t : Fin M, eCount M k c t)
      + (∑ t : Fin M, cutCount M k c t) := by
  have hp := hc.sum_pCount
  have hsum := hc.sum_block_identity hM
  have hlw := hc.sum_lw_eq_sum_cut hM
  rw [hp, hlw] at hsum
  omega

end Cyc
end XLadder

namespace XLadder
namespace Cyc

variable {M k : ℕ} [NeZero k] {c : ZMod k → V M}

lemma pEndCount_eq_zero_of_val_ne_zero (hc : Cyc M k c) (t : Fin M) (ht : t.val ≠ 0) :
    pEndCount M k c t = 0 := by
  classical
  unfold pEndCount
  have hempty : (Finset.univ.filter (fun x : ZMod k =>
      IsPEnd M (c x) (c (x + 1)) ∧ (c x).1 = t)) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro x _ hx
    rcases hx with ⟨hp, ht'⟩
    have hval : (c x).1.val = 0 := hp.1
    have := congrArg Fin.val ht'
    omega
  rw [hempty]; simp

lemma qEndCount_eq_zero_of_val_add_one_ne (hc : Cyc M k c) (t : Fin M)
    (ht : t.val + 1 ≠ M) : qEndCount M k c t = 0 := by
  classical
  unfold qEndCount
  have hempty : (Finset.univ.filter (fun x : ZMod k =>
      IsQEnd M (c x) (c (x + 1)) ∧ (c x).1 = t)) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro x _ hx
    rcases hx with ⟨hq, ht'⟩
    have hval : (c x).1.val + 1 = M := hq.1
    have := congrArg Fin.val ht'
    omega
  rw [hempty]; simp

lemma val_eq_zero_of_pEndCount_pos (hc : Cyc M k c) (t : Fin M)
    (hpos : 0 < pEndCount M k c t) : t.val = 0 := by
  classical
  unfold pEndCount at hpos
  rw [Finset.card_pos] at hpos
  rcases hpos with ⟨x, hx⟩
  have hx' : IsPEnd M (c x) (c (x + 1)) ∧ (c x).1 = t := (Finset.mem_filter.mp hx).2
  rcases hx' with ⟨hp, ht'⟩
  have hval : (c x).1.val = 0 := hp.1
  have := congrArg Fin.val ht'
  omega

lemma val_add_one_eq_M_of_qEndCount_pos (hc : Cyc M k c) (t : Fin M)
    (hpos : 0 < qEndCount M k c t) : t.val + 1 = M := by
  classical
  unfold qEndCount at hpos
  rw [Finset.card_pos] at hpos
  rcases hpos with ⟨x, hx⟩
  have hx' : IsQEnd M (c x) (c (x + 1)) ∧ (c x).1 = t := (Finset.mem_filter.mp hx).2
  rcases hx' with ⟨hq, ht'⟩
  have hval : (c x).1.val + 1 = M := hq.1
  have := congrArg Fin.val ht'
  omega

lemma lwCount_eq_zero_of_min (hc : Cyc M k c) (t : Fin M)
    (hmin : ∀ x : ZMod k, t.val ≤ (c x).1.val) : lwCount M k c t = 0 := by
  by_cases ht0 : t.val = 0
  · exact hc.lwCount_eq_zero_of_val_zero t ht0
  · rw [hc.lwCount_eq_cutCount_pred t ht0]
    apply hc.cutCount_eq_zero_of_all_right
    intro x
    have h := hmin x
    have hpred : (⟨t.val - 1, by have := t.isLt; omega⟩ : Fin M).val = t.val - 1 := rfl
    omega

end Cyc
end XLadder

namespace XLadder

lemma card_fin_val_Ico (M a b : ℕ) (hb : b ≤ M) :
    (Finset.univ.filter (fun t : Fin M => a ≤ t.val ∧ t.val < b)).card = b - a := by
  classical
  let S : Finset (Fin M) := Finset.univ.filter (fun t : Fin M => a ≤ t.val ∧ t.val < b)
  have hcard : (S.image (fun t : Fin M => t.val)).card = S.card := by
    apply Finset.card_image_of_injOn
    intro t _ u _ h
    exact Fin.ext h
  have himg : S.image (fun t : Fin M => t.val) = Finset.Ico a b := by
    ext k
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    constructor
    · rintro ⟨t, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨k, by omega⟩, ⟨h1, h2⟩, rfl⟩
  calc S.card = (S.image (fun t : Fin M => t.val)).card := hcard.symm
    _ = (Finset.Ico a b).card := by rw [himg]
    _ = b - a := Nat.card_Ico a b

lemma sum_fin_split {M : ℕ} (f : Fin M → ℕ) (i j : Fin M) (hij : i.val < j.val)
    (L R c : ℕ)
    (houtside : ∀ t : Fin M, t.val < i.val ∨ j.val < t.val → f t = 0)
    (hi : f i = L) (hj : f j = R)
    (hmid : ∀ t : Fin M, i.val < t.val → t.val < j.val → f t = c) :
    (∑ t : Fin M, f t) = L + R + c * (j.val - i.val - 1) := by
  classical
  let Smid : Finset (Fin M) := Finset.univ.filter (fun t : Fin M => i.val < t.val ∧ t.val < j.val)
  let T : Finset (Fin M) := insert i (insert j Smid)
  have hsumT : (∑ t ∈ T, f t) = ∑ t : Fin M, f t := by
    apply Finset.sum_subset (Finset.subset_univ T)
    intro t _ ht
    have hti : t ≠ i := by intro h; apply ht; simp [T, h]
    have htj : t ≠ j := by intro h; apply ht; simp [T, h]
    have hne_i : t.val ≠ i.val := fun h => hti (Fin.ext h)
    have hne_j : t.val ≠ j.val := fun h => htj (Fin.ext h)
    have hntmid : ¬ (i.val < t.val ∧ t.val < j.val) := by
      intro hm
      apply ht
      simp only [T, Smid, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr (Or.inr ⟨Fin.lt_def.mpr hm.1, Fin.lt_def.mpr hm.2⟩)
    apply houtside t
    omega
  have hi_not : i ∉ insert j Smid := by
    simp only [Finset.mem_insert, Smid, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro (h | ⟨h1, _⟩)
    · have := congrArg Fin.val h; omega
    · omega
  have hj_not : j ∉ Smid := by
    simp only [Smid, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hsumMid : (∑ t ∈ Smid, f t) = c * Smid.card := by
    have hconst : ∀ t ∈ Smid, f t = c := by
      intro t ht
      have ht' : i.val < t.val ∧ t.val < j.val := by simpa [Smid] using ht
      exact hmid t ht'.1 ht'.2
    rw [Finset.sum_congr rfl hconst]
    simp [Finset.sum_const, nsmul_eq_mul]
    ring
  have hcardMid : Smid.card = j.val - i.val - 1 := by
    have hS : Smid = Finset.univ.filter (fun t : Fin M => i.val + 1 ≤ t.val ∧ t.val < j.val) := by
      ext t
      simp only [Smid, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [hS, card_fin_val_Ico M (i.val + 1) j.val (by have := j.isLt; omega)]
    omega
  rw [← hsumT, Finset.sum_insert hi_not, Finset.sum_insert hj_not, hi, hj, hsumMid, hcardMid]
  omega

end XLadder

namespace XLadder
namespace Cyc

variable {M k : ℕ} [NeZero k] {c : ZMod k → V M}

lemma left_endpoint_data (hc : Cyc M k c) (i j : Fin M) (hij : i.val < j.val)
    (hcut : cutCount M k c i = 2) (hlw : lwCount M k c i = 0) :
    mCount M k c i = 2 ∧ eCount M k c i = pEndCount M k c i ∧
      (eCount M k c i = 0 ∨ eCount M k c i = 1) ∧
      (eCount M k c i = 1 → i.val = 0) := by
  classical
  have hqc2le := hc.qcCount_le_two i
  have hqc2ge : 2 ≤ qcCount M k c i := hc.two_le_qcCount_of_cutCount_eq_two i hcut
  have hqc : qcCount M k c i = 2 := by omega
  have hqend0 : qEndCount M k c i = 0 := by
    apply hc.qEndCount_eq_zero_of_val_add_one_ne
    have := j.isLt
    omega
  have hqid := hc.qc_incidence_identity i
  rw [hqc, hqend0, hcut] at hqid
  have hm : mCount M k c i = 2 := by omega
  have heq : eCount M k c i = pEndCount M k c i := by
    rw [hc.eCount_split i, hqend0]; simp
  have htot := hc.block_incidence_identity i
  rw [hm, hlw, hcut] at htot
  have hp4 := hc.pCount_le_four i
  have he01 : eCount M k c i = 0 ∨ eCount M k c i = 1 := by omega
  refine ⟨hm, heq, he01, ?_⟩
  intro he1
  have hpos : 0 < pEndCount M k c i := by omega
  exact hc.val_eq_zero_of_pEndCount_pos i hpos

lemma right_endpoint_data (hc : Cyc M k c) (i j : Fin M) (hij : i.val < j.val)
    (hlw : lwCount M k c j = 2) (hrw : cutCount M k c j = 0) :
    mCount M k c j = 2 ∧ eCount M k c j = qEndCount M k c j ∧
      (eCount M k c j = 0 ∨ eCount M k c j = 1) ∧
      (eCount M k c j = 1 → j.val + 1 = M) := by
  classical
  have hj0 : j.val ≠ 0 := by omega
  have hpc2le := hc.pcCount_le_two j
  have hpc2ge : 2 ≤ pcCount M k c j := hc.two_le_pcCount_of_lwCount_eq_two j hj0 hlw
  have hpc : pcCount M k c j = 2 := by omega
  have hpend0 : pEndCount M k c j = 0 := hc.pEndCount_eq_zero_of_val_ne_zero j hj0
  have hpid := hc.pc_incidence_identity j
  rw [hpc, hpend0, hlw] at hpid
  have hm : mCount M k c j = 2 := by omega
  have heq : eCount M k c j = qEndCount M k c j := by
    rw [hc.eCount_split j, hpend0]; simp
  have htot := hc.block_incidence_identity j
  rw [hm, hlw, hrw] at htot
  have hp4 := hc.pCount_le_four j
  have he01 : eCount M k c j = 0 ∨ eCount M k c j = 1 := by omega
  refine ⟨hm, heq, he01, ?_⟩
  intro he1
  have hpos : 0 < qEndCount M k c j := by omega
  exact hc.val_add_one_eq_M_of_qEndCount_pos j hpos

lemma interior_data (hc : Cyc M k c) (t : Fin M)
    (hlw : lwCount M k c t = 2) (hrw : cutCount M k c t = 2)
    (ht0 : t.val ≠ 0) (htlast : t.val + 1 ≠ M) :
    mCount M k c t = 2 ∧ eCount M k c t = 0 := by
  classical
  have hpc2le := hc.pcCount_le_two t
  have hpc2ge : 2 ≤ pcCount M k c t := hc.two_le_pcCount_of_lwCount_eq_two t ht0 hlw
  have hpc : pcCount M k c t = 2 := by omega
  have hqc2le := hc.qcCount_le_two t
  have hqc2ge : 2 ≤ qcCount M k c t := hc.two_le_qcCount_of_cutCount_eq_two t hrw
  have hqc : qcCount M k c t = 2 := by omega
  have hpcount : pCount M k c t = 4 := by
    rw [hc.pCount_split t, hpc, hqc]
  have hpend0 : pEndCount M k c t = 0 := hc.pEndCount_eq_zero_of_val_ne_zero t ht0
  have hqend0 : qEndCount M k c t = 0 := hc.qEndCount_eq_zero_of_val_add_one_ne t htlast
  have he0 : eCount M k c t = 0 := by
    rw [hc.eCount_split t, hpend0, hqend0]
  have htot := hc.block_incidence_identity t
  rw [hpcount, he0, hlw, hrw] at htot
  have hm : mCount M k c t = 2 := by omega
  exact ⟨hm, he0⟩

lemma m_e_zero_outside (hc : Cyc M k c) (i j : Fin M)
    (hbounds : ∀ x : ZMod k, i.val ≤ (c x).1.val ∧ (c x).1.val ≤ j.val)
    (t : Fin M) (hout : t.val < i.val ∨ j.val < t.val) :
    mCount M k c t = 0 ∧ eCount M k c t = 0 := by
  classical
  have hp0 : pCount M k c t = 0 := by
    unfold pCount
    have hempty : (Finset.univ.filter (fun x : ZMod k => (c x).1 = t)) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro x _ hx
      have hb1 := (hbounds x).1
      have hb2 := (hbounds x).2
      have hv : (c x).1.val = t.val := by rw [hx]
      omega
    rw [hempty]; simp
  have hcut0 : cutCount M k c t = 0 := by
    rcases hout with hlt | hgt
    · apply hc.cutCount_eq_zero_of_all_right
      intro x
      have := (hbounds x).1
      omega
    · apply hc.cutCount_eq_zero_of_all_left
      intro x
      have := (hbounds x).2
      omega
  have hlw0 : lwCount M k c t = 0 := by
    rcases hout with hlt | hgt
    · by_cases ht0 : t.val = 0
      · exact hc.lwCount_eq_zero_of_val_zero t ht0
      · rw [hc.lwCount_eq_cutCount_pred t ht0]
        apply hc.cutCount_eq_zero_of_all_right
        intro x
        have hb := (hbounds x).1
        have hpred : (⟨t.val - 1, by have := t.isLt; omega⟩ : Fin M).val = t.val - 1 := rfl
        omega
    · have ht0 : t.val ≠ 0 := by omega
      rw [hc.lwCount_eq_cutCount_pred t ht0]
      apply hc.cutCount_eq_zero_of_all_left
      intro x
      have hb := (hbounds x).2
      have hpred : (⟨t.val - 1, by have := t.isLt; omega⟩ : Fin M).val = t.val - 1 := rfl
      omega
  have htot := hc.block_incidence_identity t
  rw [hp0, hcut0, hlw0] at htot
  omega

end Cyc
end XLadder

namespace XLadder

def InS (M k : ℕ) : Prop :=
  k = 3 ∨ k = 4 ∨ k = 4 * M ∨
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ M - 1 ∧ (k = 4 * d + 2 ∨ k = 4 * d + 3)

namespace Cyc

variable {M k : ℕ} [NeZero k] {c : ZMod k → V M}

lemma cycle_length_mem_S (hc : Cyc M k c) : InS M k := by
  classical
  rcases hc.visited_interval with ⟨i, j, hivi, hivj, hbounds, hinterval⟩
  have hM : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  by_cases hijeq : i.val = j.val
  · have hji : i = j := Fin.ext hijeq
    have hall : ∀ x : ZMod k, (c x).1 = i := by
      intro x
      apply Fin.ext
      have hb1 := (hbounds x).1
      have hb2 := (hbounds x).2
      omega
    have hpfilter : (Finset.univ.filter (fun x : ZMod k => (c x).1 = i)) = Finset.univ := by
      ext x
      simp [hall x]
    have hp : pCount M k c i = k := by
      unfold pCount
      rw [hpfilter]
      simpa using (ZMod.card k)
    have hp4 := hc.pCount_le_four i
    have hk3 := hc.hk
    have hk43 : k = 3 ∨ k = 4 := by omega
    rw [hp] at hp4
    rcases hk43 with h3 | h4
    · exact Or.inl h3
    · exact Or.inr (Or.inl h4)
  · have hij_le : i.val ≤ j.val := by
      rcases hivi with ⟨x, hx⟩
      have := (hbounds x).2
      omega
    have hij : i.val < j.val := by omega
    -- left endpoint
    have hcut_i : cutCount M k c i = 2 := by
      apply hc.cutCount_eq_two_of_both_sides i
      · rcases hivi with ⟨x, hx⟩; exact ⟨x, by omega⟩
      · rcases hivj with ⟨y, hy⟩; exact ⟨y, by omega⟩
    have hlw_i : lwCount M k c i = 0 :=
      hc.lwCount_eq_zero_of_min i (fun x => (hbounds x).1)
    have hdata_i := hc.left_endpoint_data i j hij hcut_i hlw_i
    rcases hdata_i with ⟨hmi, heqi, hei01, hei1zero⟩
    -- right endpoint
    have hcut_j : cutCount M k c j = 0 :=
      hc.cutCount_eq_zero_of_all_left j (fun x => (hbounds x).2)
    have hj0 : j.val ≠ 0 := by omega
    have hlw_j : lwCount M k c j = 2 := by
      rw [hc.lwCount_eq_cutCount_pred j hj0]
      have htp : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin M).val = j.val - 1 := rfl
      apply hc.cutCount_eq_two_of_both_sides ⟨j.val - 1, by have := j.isLt; omega⟩
      · rcases hivi with ⟨x, hx⟩
        exact ⟨x, by omega⟩
      · rcases hivj with ⟨y, hy⟩
        exact ⟨y, by omega⟩
    have hdata_j := hc.right_endpoint_data i j hij hlw_j hcut_j
    rcases hdata_j with ⟨hmj, heqj, hej01, hej1last⟩
    -- interior blocks
    have hmid_data : ∀ t : Fin M, i.val < t.val → t.val < j.val →
        mCount M k c t = 2 ∧ eCount M k c t = 0 := by
      intro t hit htj
      have ht0 : t.val ≠ 0 := by omega
      have htlast : t.val + 1 ≠ M := by have := j.isLt; omega
      have hcut_t : cutCount M k c t = 2 := by
        apply hc.cutCount_eq_two_of_both_sides t
        · rcases hivi with ⟨x, hx⟩; exact ⟨x, by omega⟩
        · rcases hivj with ⟨y, hy⟩; exact ⟨y, by omega⟩
      have hlw_t : lwCount M k c t = 2 := by
        rw [hc.lwCount_eq_cutCount_pred t ht0]
        have hpredval : (⟨t.val - 1, by have := t.isLt; omega⟩ : Fin M).val = t.val - 1 := rfl
        apply hc.cutCount_eq_two_of_both_sides ⟨t.val - 1, by have := t.isLt; omega⟩
        · rcases hivi with ⟨x, hx⟩; exact ⟨x, by omega⟩
        · rcases hivj with ⟨y, hy⟩; exact ⟨y, by omega⟩
      exact hc.interior_data t hlw_t hcut_t ht0 htlast
    -- sum of m + e
    have hsum_me : (∑ t : Fin M, (mCount M k c t + eCount M k c t))
        = (mCount M k c i + eCount M k c i) + (mCount M k c j + eCount M k c j)
          + 2 * (j.val - i.val - 1) := by
      apply sum_fin_split (fun t : Fin M => mCount M k c t + eCount M k c t) i j hij
      · intro t hout
        have hz := hc.m_e_zero_outside i j hbounds t hout
        omega
      · rfl
      · rfl
      · intro t hit htj
        have hd := hmid_data t hit htj
        omega
    -- sum of cut counts
    have hcutval : ∀ t : Fin M,
        cutCount M k c t = if i.val ≤ t.val ∧ t.val < j.val then 2 else 0 := by
      intro t
      by_cases hcond : i.val ≤ t.val ∧ t.val < j.val
      · rw [if_pos hcond]
        apply hc.cutCount_eq_two_of_both_sides t
        · rcases hivi with ⟨x, hx⟩; exact ⟨x, by omega⟩
        · rcases hivj with ⟨y, hy⟩; exact ⟨y, by omega⟩
      · rw [if_neg hcond]
        by_cases hlt : t.val < i.val
        · apply hc.cutCount_eq_zero_of_all_right
          intro x; have := (hbounds x).1; omega
        · apply hc.cutCount_eq_zero_of_all_left
          intro x
          have hb := (hbounds x).2
          have hle : j.val ≤ t.val := by omega
          omega
    have hsum_cut : (∑ t : Fin M, cutCount M k c t) = 2 * (j.val - i.val) := by
      calc (∑ t : Fin M, cutCount M k c t)
          = ∑ t : Fin M, (if i.val ≤ t.val ∧ t.val < j.val then 2 else 0) := by
            apply Finset.sum_congr rfl; intro t _; exact hcutval t
        _ = 2 * (Finset.univ.filter (fun t : Fin M => i.val ≤ t.val ∧ t.val < j.val)).card := by
            exact sum_ite_two Finset.univ (fun t : Fin M => i.val ≤ t.val ∧ t.val < j.val)
        _ = 2 * (j.val - i.val) := by
            rw [card_fin_val_Ico M i.val j.val (le_of_lt j.isLt)]
    -- length formula
    have hform := hc.cycle_length_formula hM
    rw [← Finset.sum_add_distrib] at hform
    rw [hsum_me, hsum_cut] at hform
    -- rewrite endpoint values
    have hL : mCount M k c i + eCount M k c i = 2 + eCount M k c i := by omega
    have hR : mCount M k c j + eCount M k c j = 2 + eCount M k c j := by omega
    rw [hL, hR] at hform
    -- case analysis on e_i, e_j
    have hd1 : 1 ≤ j.val - i.val := by omega
    have hdM : j.val - i.val ≤ M - 1 := by have := j.isLt; omega
    rcases hei01 with hei0 | hei1 <;> rcases hej01 with hej0 | hej1
    · -- both 0
      right; right; right
      refine ⟨j.val - i.val, hd1, hdM, Or.inl ?_⟩
      omega
    · -- e_i=0, e_j=1
      right; right; right
      refine ⟨j.val - i.val, hd1, hdM, Or.inr ?_⟩
      omega
    · -- e_i=1, e_j=0
      right; right; right
      refine ⟨j.val - i.val, hd1, hdM, Or.inr ?_⟩
      omega
    · -- both 1
      have hival0 := hei1zero hei1
      have hjlast := hej1last hej1
      right; right; left
      have hdM' : j.val - i.val = M - 1 := by omega
      omega

end Cyc
end XLadder

namespace XLadder


end XLadder

namespace XLadder

lemma eq_pair_of_vals {M : ℕ} {w : V M} {b : Fin M} {a : Fin 4}
    (h1 : w.1.val = b.val) (h2 : w.2.val = a.val) : w = (b, a) :=
  Prod.ext (Fin.ext h1) (Fin.ext h2)

lemma adj_of_block (M : ℕ) {u v : V M}
    (hblock : u.1.val = v.1.val)
    (h : (u.2.val < 2 ∧ 2 ≤ v.2.val) ∨ (v.2.val < 2 ∧ 2 ≤ u.2.val)) : Adj M u v := by
  rcases h with hpq | hqp
  · exact Or.inl (Or.inl ⟨hblock, hpq.1, hpq.2⟩)
  · exact Or.inr (Or.inl ⟨hblock.symm, hqp.1, hqp.2⟩)

lemma adj_of_wire (M : ℕ) {u v : V M} (h : IsWire M u v) : Adj M u v := by
  unfold IsWire at h
  rcases h with h1 | h1 | h1 | h1
  · exact Or.inl (Or.inr (Or.inl h1))
  · exact Or.inl (Or.inr (Or.inr (Or.inl h1)))
  · exact Or.inr (Or.inr (Or.inl h1))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))

lemma adj_of_pEnd (M : ℕ) {u v : V M} (h : IsPEnd M u v) : Adj M u v := by
  unfold IsPEnd at h
  rcases h with ⟨hu0, hv0, h | h⟩
  · rcases h with ⟨hu, hv⟩
    exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨hu0, hv0, hu, hv⟩))))
  · rcases h with ⟨hu, hv⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hv0, hu0, hv, hu⟩))))

lemma adj_of_qEnd (M : ℕ) {u v : V M} (h : IsQEnd M u v) : Adj M u v := by
  unfold IsQEnd at h
  rcases h with ⟨huM, hvM, h | h⟩
  · rcases h with ⟨hu, hv⟩
    exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨huM, hvM, hu, hv⟩))))
  · rcases h with ⟨hu, hv⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hvM, huM, hv, hu⟩))))

noncomputable def nbrs (M : ℕ) (u : V M) : Finset (V M) := by
  classical
  have hu1 := u.1.isLt
  have hu2 := u.2.isLt
  by_cases hp : u.2.val < 2
  · by_cases h0 : u.1.val = 0
    · exact { (u.1, (2 : Fin 4)),
              (u.1, (3 : Fin 4)),
              (u.1, (⟨1 - u.2.val, by omega⟩ : Fin 4)) }
    · exact { (u.1, (2 : Fin 4)),
              (u.1, (3 : Fin 4)),
              ((⟨u.1.val - 1, by omega⟩ : Fin M),
               (⟨u.2.val + 2, by omega⟩ : Fin 4)) }
  · by_cases hM : u.1.val + 1 = M
    · exact { (u.1, (0 : Fin 4)),
              (u.1, (1 : Fin 4)),
              (u.1, (⟨5 - u.2.val, by omega⟩ : Fin 4)) }
    · exact { (u.1, (0 : Fin 4)),
              (u.1, (1 : Fin 4)),
              ((⟨u.1.val + 1, by omega⟩ : Fin M),
               (⟨u.2.val - 2, by omega⟩ : Fin 4)) }

lemma mem_nbrs_iff (M : ℕ) (u v : V M) : v ∈ nbrs M u ↔ Adj M u v := by
  classical
  have hu1 := u.1.isLt
  have hu2 := u.2.isLt
  unfold nbrs
  split_ifs with hp h0 hM
  · -- p, block 0
    have hpp : u.2.val = 0 ∨ u.2.val = 1 := by
      by_cases h : u.2.val = 0
      · left; exact h
      · right; omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact adj_of_block M rfl (Or.inl ⟨hp, by norm_num⟩)
      · exact adj_of_block M rfl (Or.inl ⟨hp, by norm_num⟩)
      · rcases hpp with h2 | h2
        · have hv : (⟨1 - u.2.val, by omega⟩ : Fin 4).val = 1 := by dsimp; omega
          exact adj_of_pEnd M ⟨h0, h0, Or.inl ⟨h2, hv⟩⟩
        · have hv : (⟨1 - u.2.val, by omega⟩ : Fin 4).val = 0 := by dsimp; omega
          exact adj_of_pEnd M ⟨h0, h0, Or.inr ⟨by omega, hv⟩⟩
    · intro h
      rcases h.category with hb | hw | hpe | hq
      · unfold IsBlock at hb
        rcases hb with ⟨hbeq, h1 | h1⟩
        · have hv : v.2.val = 2 ∨ v.2.val = 3 := by
            by_cases h2 : v.2.val = 2
            · left; exact h2
            · right; have := v.2.isLt; omega
          rcases hv with hv2 | hv3
          · left; exact eq_pair_of_vals (by omega) hv2
          · right; left; exact eq_pair_of_vals (by omega) hv3
        · omega
      · unfold IsWire at hw; omega
      · unfold IsPEnd at hpe
        rcases hpe with ⟨h1, h2, h3 | h3⟩
        · rcases h3 with ⟨hu0, hv1⟩
          have ht : (⟨1 - u.2.val, by omega⟩ : Fin 4).val = 1 := by dsimp; omega
          right; right; exact eq_pair_of_vals (by omega) (by omega)
        · rcases h3 with ⟨hu1, hv0⟩
          have ht : (⟨1 - u.2.val, by omega⟩ : Fin 4).val = 0 := by dsimp; omega
          right; right; exact eq_pair_of_vals (by omega) (by omega)
      · unfold IsQEnd at hq; omega
  · -- p, block >0
    have hpp : u.2.val = 0 ∨ u.2.val = 1 := by
      by_cases h : u.2.val = 0
      · left; exact h
      · right; omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact adj_of_block M rfl (Or.inl ⟨hp, by norm_num⟩)
      · exact adj_of_block M rfl (Or.inl ⟨hp, by norm_num⟩)
      · rcases hpp with h2 | h2
        · have hv2 : (⟨u.2.val + 2, by omega⟩ : Fin 4).val = 2 := by dsimp; omega
          have hstep : ((⟨u.1.val - 1, by omega⟩ : Fin M)).val + 1 = u.1.val := by dsimp; omega
          exact adj_of_wire M (Or.inr (Or.inr (Or.inl ⟨hv2, h2, hstep⟩)))
        · have hv3 : (⟨u.2.val + 2, by omega⟩ : Fin 4).val = 3 := by dsimp; omega
          have hstep : ((⟨u.1.val - 1, by omega⟩ : Fin M)).val + 1 = u.1.val := by dsimp; omega
          exact adj_of_wire M (Or.inr (Or.inr (Or.inr ⟨hv3, h2, hstep⟩)))
    · intro h
      rcases h.category with hb | hw | hpe | hq
      · unfold IsBlock at hb
        rcases hb with ⟨hbeq, h1 | h1⟩
        · have hv : v.2.val = 2 ∨ v.2.val = 3 := by
            by_cases h2 : v.2.val = 2
            · left; exact h2
            · right; have := v.2.isLt; omega
          rcases hv with hv2 | hv3
          · left; exact eq_pair_of_vals (by omega) hv2
          · right; left; exact eq_pair_of_vals (by omega) hv3
        · omega
      · unfold IsWire at hw
        rcases hw with hw1 | hw2 | hw3 | hw4
        · omega
        · omega
        · rcases hw3 with ⟨hv2, hu0, hstep⟩
          right; right
          apply eq_pair_of_vals
          · dsimp; omega
          · dsimp; omega
        · rcases hw4 with ⟨hv3, hu1', hstep⟩
          right; right
          apply eq_pair_of_vals
          · dsimp; omega
          · dsimp; omega
      · unfold IsPEnd at hpe; omega
      · unfold IsQEnd at hq; omega
  · -- q, last block
    have hqq : u.2.val = 2 ∨ u.2.val = 3 := by
      by_cases h : u.2.val = 2
      · left; exact h
      · right; omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact adj_of_block M rfl (Or.inr ⟨by norm_num, by omega⟩)
      · exact adj_of_block M rfl (Or.inr ⟨by norm_num, by omega⟩)
      · rcases hqq with h2 | h3
        · have hv : (⟨5 - u.2.val, by omega⟩ : Fin 4).val = 3 := by dsimp; omega
          exact adj_of_qEnd M ⟨hM, hM, Or.inl ⟨h2, hv⟩⟩
        · have hv : (⟨5 - u.2.val, by omega⟩ : Fin 4).val = 2 := by dsimp; omega
          exact adj_of_qEnd M ⟨hM, hM, Or.inr ⟨h3, hv⟩⟩
    · intro h
      rcases h.category with hb | hw | hpe | hq
      · unfold IsBlock at hb
        rcases hb with ⟨hbeq, h1 | h1⟩
        · omega
        · have hv : v.2.val = 0 ∨ v.2.val = 1 := by
            by_cases h2 : v.2.val = 0
            · left; exact h2
            · right; have := v.2.isLt; omega
          rcases hv with hv0 | hv1
          · left; exact eq_pair_of_vals (by omega) hv0
          · right; left; exact eq_pair_of_vals (by omega) hv1
      · unfold IsWire at hw; omega
      · unfold IsPEnd at hpe; omega
      · unfold IsQEnd at hq
        rcases hq with ⟨h1, h2, h3 | h3⟩
        · rcases h3 with ⟨hu2, hv3⟩
          have ht : (⟨5 - u.2.val, by omega⟩ : Fin 4).val = 3 := by dsimp; omega
          right; right; exact eq_pair_of_vals (by omega) (by omega)
        · rcases h3 with ⟨hu3, hv2⟩
          have ht : (⟨5 - u.2.val, by omega⟩ : Fin 4).val = 2 := by dsimp; omega
          right; right; exact eq_pair_of_vals (by omega) (by omega)
  · -- q, not last
    have hqq : u.2.val = 2 ∨ u.2.val = 3 := by
      by_cases h : u.2.val = 2
      · left; exact h
      · right; omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact adj_of_block M rfl (Or.inr ⟨by norm_num, by omega⟩)
      · exact adj_of_block M rfl (Or.inr ⟨by norm_num, by omega⟩)
      · rcases hqq with h2 | h3
        · have hv0 : (⟨u.2.val - 2, by omega⟩ : Fin 4).val = 0 := by dsimp; omega
          have hstep : ((⟨u.1.val + 1, by omega⟩ : Fin M)).val = u.1.val + 1 := rfl
          exact adj_of_wire M (Or.inl ⟨h2, hv0, hstep⟩)
        · have hv1 : (⟨u.2.val - 2, by omega⟩ : Fin 4).val = 1 := by dsimp; omega
          have hstep : ((⟨u.1.val + 1, by omega⟩ : Fin M)).val = u.1.val + 1 := rfl
          exact adj_of_wire M (Or.inr (Or.inl ⟨h3, hv1, hstep⟩))
    · intro h
      rcases h.category with hb | hw | hpe | hq
      · unfold IsBlock at hb
        rcases hb with ⟨hbeq, h1 | h1⟩
        · omega
        · have hv : v.2.val = 0 ∨ v.2.val = 1 := by
            by_cases h2 : v.2.val = 0
            · left; exact h2
            · right; have := v.2.isLt; omega
          rcases hv with hv0 | hv1
          · left; exact eq_pair_of_vals (by omega) hv0
          · right; left; exact eq_pair_of_vals (by omega) hv1
      · unfold IsWire at hw
        rcases hw with hw1 | hw2 | hw3 | hw4
        · rcases hw1 with ⟨hu2, hv0, hstep⟩
          right; right
          apply eq_pair_of_vals
          · dsimp; omega
          · dsimp; omega
        · rcases hw2 with ⟨hu3, hv1, hstep⟩
          right; right
          apply eq_pair_of_vals
          · dsimp; omega
          · dsimp; omega
        · omega
        · omega
      · unfold IsPEnd at hpe; omega
      · unfold IsQEnd at hq; omega

end XLadder

namespace XLadder

lemma card_triple {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset α).card = 3 := by
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hbc]
  · simp [hab, hac]

lemma ne_of_local_val {M : ℕ} {b1 b2 : Fin M} {a c : Fin 4} (h : a.val ≠ c.val) :
    ((b1, a) : V M) ≠ (b2, c) := by
  intro hh
  have := congrArg (fun v : V M => v.2.val) hh
  simp at this
  exact h this

lemma ne_of_block_val {M : ℕ} {b1 b2 : Fin M} {a c : Fin 4} (h : b1.val ≠ b2.val) :
    ((b1, a) : V M) ≠ (b2, c) := by
  intro hh
  have := congrArg (fun v : V M => v.1.val) hh
  simp at this
  exact h this

lemma card_nbrs (M : ℕ) (u : V M) : (nbrs M u).card = 3 := by
  classical
  have hu1 := u.1.isLt
  have hu2 := u.2.isLt
  unfold nbrs
  split_ifs with hp h0 hM
  · apply card_triple
    · exact ne_of_local_val (by norm_num)
    · exact ne_of_local_val (by dsimp; omega)
    · exact ne_of_local_val (by dsimp; omega)
  · apply card_triple
    · exact ne_of_local_val (by norm_num)
    · exact ne_of_block_val (by dsimp; omega)
    · exact ne_of_block_val (by dsimp; omega)
  · apply card_triple
    · exact ne_of_local_val (by norm_num)
    · exact ne_of_local_val (by dsimp; omega)
    · exact ne_of_local_val (by dsimp; omega)
  · apply card_triple
    · exact ne_of_local_val (by norm_num)
    · exact ne_of_block_val (by dsimp; omega)
    · exact ne_of_block_val (by dsimp; omega)

instance (M : ℕ) : DecidableRel (G M).Adj := fun u v =>
  inferInstanceAs (Decidable (Adj M u v))


lemma cubic (M : ℕ) (u : V M) : (G M).degree u = 3 := by
  have h : (G M).neighborFinset u = nbrs M u := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    simpa [G] using (mem_nbrs_iff M u v).symm
  change ((G M).neighborFinset u).card = 3
  rw [h, card_nbrs]

end XLadder

namespace XLadder

lemma cyc_of_list {M k : ℕ} [NeZero k] (hk : 3 ≤ k) (l : List (V M))
    (hlen : l.length = k) (hnd : l.Nodup)
    (hadj : ∀ (i : ℕ) (hi : i + 1 < k),
      (G M).Adj (l.get ⟨i, by omega⟩) (l.get ⟨i + 1, by omega⟩))
    (hlast : (G M).Adj (l.get ⟨k - 1, by omega⟩) (l.get ⟨0, by omega⟩)) :
    Cyc M k (fun x => l.get ⟨x.val, by rw [hlen]; exact ZMod.val_lt x⟩) := by
  refine ⟨hk, ?_, ?_⟩
  · intro x y hxy
    apply ZMod.val_injective k
    have hfin : (⟨x.val, by rw [hlen]; exact ZMod.val_lt x⟩ : Fin l.length) =
        ⟨y.val, by rw [hlen]; exact ZMod.val_lt y⟩ := hnd.injective_get hxy
    exact congrArg Fin.val hfin
  · intro x
    have hxlt := ZMod.val_lt x
    have h1val : (1 : ZMod k).val = 1 := by
      exact ZMod.val_one'' (by omega)
    have hsumval : (x + 1).val = (x.val + 1) % k := by
      rw [ZMod.val_add, h1val]
    by_cases hcase : x.val + 1 < k
    · have hsucc : (x + 1).val = x.val + 1 := by
        rw [hsumval]
        exact Nat.mod_eq_of_lt hcase
      have hidx : (⟨(x + 1).val, by rw [hlen]; exact ZMod.val_lt (x + 1)⟩ : Fin l.length) =
          ⟨x.val + 1, by omega⟩ := by
        apply Fin.ext
        exact hsucc
      have hgoal : (G M).Adj
          (l.get ⟨x.val, by rw [hlen]; exact hxlt⟩)
          (l.get ⟨(x + 1).val, by rw [hlen]; exact ZMod.val_lt (x + 1)⟩) := by
        rw [hidx]
        exact hadj x.val hcase
      exact hgoal
    · have hxlast : x.val = k - 1 := by omega
      have hsucc0 : (x + 1).val = 0 := by
        rw [hsumval, hxlast]
        have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
        rw [hk1, Nat.mod_self]
      have hidx0 : (⟨(x + 1).val, by rw [hlen]; exact ZMod.val_lt (x + 1)⟩ : Fin l.length) =
          ⟨0, by omega⟩ := by
        apply Fin.ext
        exact hsucc0
      have hidxlast : (⟨x.val, by rw [hlen]; exact hxlt⟩ : Fin l.length) =
          ⟨k - 1, by omega⟩ := by
        apply Fin.ext
        exact hxlast
      have hgoal : (G M).Adj
          (l.get ⟨x.val, by rw [hlen]; exact hxlt⟩)
          (l.get ⟨(x + 1).val, by rw [hlen]; exact ZMod.val_lt (x + 1)⟩) := by
        rw [hidxlast, hidx0]
        exact hlast
      exact hgoal

end XLadder

namespace XLadder
namespace Cyc

variable {M k : ℕ} [NeZero k] {c : ZMod k → V M}

lemma no_mul_eight_of_odd (hc : Cyc M k c) (hodd : Odd M) : ¬ 8 ∣ k := by
  have hS := hc.cycle_length_mem_S
  rintro ⟨q, hq⟩
  rcases hS with h3 | h4 | h4M | ⟨d, hd1, hdM, h43⟩
  · omega
  · omega
  · rcases hodd with ⟨m, hm⟩
    omega
  · rcases h43 with h2 | h3 <;> omega

end Cyc
end XLadder


open XLadder
open scoped BigOperators

namespace XLadder

def iter {α : Type*} (f : α → α) : ℕ → α → α
  | 0, v => v
  | n + 1, v => f (iter f n v)

@[simp] lemma iter_zero {α : Type*} (f : α → α) (v : α) : iter f 0 v = v := rfl
@[simp] lemma iter_succ {α : Type*} (f : α → α) (n : ℕ) (v : α) :
    iter f (n + 1) v = f (iter f n v) := rfl

lemma iter_succ_apply {α : Type*} (f : α → α) (n : ℕ) (v : α) :
    iter f (n + 1) v = iter f n (f v) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [iter_succ]
    rw [ih v]
    exact (iter_succ f n (f v)).symm

lemma cyc_of_orbit {M k : ℕ} [NeZero k] (hk : 3 ≤ k) (f : V M → V M) (v0 : V M)
    (hperiod : iter f k v0 = v0)
    (hdistinct : ∀ i j : ℕ, i < k → j < k → i < j → iter f i v0 ≠ iter f j v0)
    (hadj : ∀ n : ℕ, n < k → (G M).Adj (iter f n v0) (iter f (n + 1) v0)) :
    Cyc M k (fun x => iter f x.val v0) := by
  refine ⟨hk, ?_, ?_⟩
  · intro x y hxy
    have hx := ZMod.val_lt x
    have hy := ZMod.val_lt y
    apply ZMod.val_injective k
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hdistinct x.val y.val hx hy hlt hxy
    · exact hdistinct y.val x.val hy hx hgt hxy.symm
  · intro x
    have hxlt := ZMod.val_lt x
    have h1val : (1 : ZMod k).val = 1 := by exact ZMod.val_one'' (by omega)
    have hsumval : (x + 1).val = (x.val + 1) % k := by
      rw [ZMod.val_add, h1val]
    by_cases hcase : x.val + 1 < k
    · have hsucc : (x + 1).val = x.val + 1 := by
        rw [hsumval]; exact Nat.mod_eq_of_lt hcase
      change (G M).Adj (iter f x.val v0) (iter f (x + 1).val v0)
      rw [hsucc]
      exact hadj x.val hxlt
    · have hxlast : x.val = k - 1 := by omega
      have hsucc0 : (x + 1).val = 0 := by
        rw [hsumval, hxlast]
        have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
        rw [hk1, Nat.mod_self]
      change (G M).Adj (iter f x.val v0) (iter f (x + 1).val v0)
      rw [hsucc0]
      have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
      have had := hadj (k - 1) (by omega)
      rw [hk1, hperiod] at had
      rw [iter_zero]
      rw [hxlast]
      exact had

end XLadder

namespace XLadder

lemma adj_p1_q1 (M : ℕ) (i : Fin M) : Adj M (i, (0 : Fin 4)) (i, (2 : Fin 4)) :=
  adj_of_block M rfl (Or.inl ⟨by norm_num, by norm_num⟩)

lemma adj_p1_q2 (M : ℕ) (i : Fin M) : Adj M (i, (0 : Fin 4)) (i, (3 : Fin 4)) :=
  adj_of_block M rfl (Or.inl ⟨by norm_num, by norm_num⟩)

lemma adj_p2_q1 (M : ℕ) (i : Fin M) : Adj M (i, (1 : Fin 4)) (i, (2 : Fin 4)) :=
  adj_of_block M rfl (Or.inl ⟨by norm_num, by norm_num⟩)

lemma adj_q1_p2 (M : ℕ) (i : Fin M) : Adj M (i, (2 : Fin 4)) (i, (1 : Fin 4)) :=
  adj_of_block M rfl (Or.inr ⟨by norm_num, by norm_num⟩)

lemma adj_p2_q2 (M : ℕ) (i : Fin M) : Adj M (i, (1 : Fin 4)) (i, (3 : Fin 4)) :=
  adj_of_block M rfl (Or.inl ⟨by norm_num, by norm_num⟩)

lemma adj_q2_p2 (M : ℕ) (i : Fin M) : Adj M (i, (3 : Fin 4)) (i, (1 : Fin 4)) :=
  adj_of_block M rfl (Or.inr ⟨by norm_num, by norm_num⟩)

lemma adj_q2_p1 (M : ℕ) (i : Fin M) : Adj M (i, (3 : Fin 4)) (i, (0 : Fin 4)) :=
  adj_of_block M rfl (Or.inr ⟨by norm_num, by norm_num⟩)

lemma adj_q1_p1 (M : ℕ) (i : Fin M) : Adj M (i, (2 : Fin 4)) (i, (0 : Fin 4)) :=
  adj_of_block M rfl (Or.inr ⟨by norm_num, by norm_num⟩)

lemma adj_wire1 (M : ℕ) {i j : Fin M} (h : j.val = i.val + 1) :
    Adj M (i, (2 : Fin 4)) (j, (0 : Fin 4)) := by
  apply adj_of_wire
  unfold IsWire
  left
  exact ⟨rfl, rfl, h.symm⟩

lemma adj_wire2 (M : ℕ) {i j : Fin M} (h : j.val = i.val + 1) :
    Adj M (i, (3 : Fin 4)) (j, (1 : Fin 4)) := by
  apply adj_of_wire
  unfold IsWire
  right; left
  exact ⟨rfl, rfl, h.symm⟩

lemma adj_wire1_rev (M : ℕ) {i j : Fin M} (h : i.val = j.val + 1) :
    Adj M (j, (2 : Fin 4)) (i, (0 : Fin 4)) :=
  adj_wire1 M (i := j) (j := i) h

lemma adj_wire2_rev (M : ℕ) {i j : Fin M} (h : i.val = j.val + 1) :
    Adj M (j, (3 : Fin 4)) (i, (1 : Fin 4)) :=
  adj_wire2 M (i := j) (j := i) h

lemma adj_pend (M : ℕ) {i : Fin M} (h : i.val = 0) :
    Adj M (i, (0 : Fin 4)) (i, (1 : Fin 4)) := by
  apply adj_of_pEnd
  unfold IsPEnd
  exact ⟨h, h, Or.inl ⟨rfl, rfl⟩⟩

lemma adj_pend_rev (M : ℕ) {i : Fin M} (h : i.val = 0) :
    Adj M (i, (1 : Fin 4)) (i, (0 : Fin 4)) :=
  Adj_symm M _ _ (adj_pend M h)

lemma adj_qend (M : ℕ) {i : Fin M} (h : i.val + 1 = M) :
    Adj M (i, (2 : Fin 4)) (i, (3 : Fin 4)) := by
  apply adj_of_qEnd
  unfold IsQEnd
  exact ⟨h, h, Or.inl ⟨rfl, rfl⟩⟩

lemma adj_qend_rev (M : ℕ) {i : Fin M} (h : i.val + 1 = M) :
    Adj M (i, (3 : Fin 4)) (i, (2 : Fin 4)) :=
  Adj_symm M _ _ (adj_qend M h)

noncomputable def next42 (M d : ℕ) (hdM : d < M) (u : V M) : V M :=
  if h0 : u.2.val = 0 then (u.1, (2 : Fin 4))
  else if h2 : u.2.val = 2 then
    (if h : u.1.val < d then
      ((⟨u.1.val + 1, by have := u.1.isLt; omega⟩ : Fin M), (0 : Fin 4))
     else (u.1, (1 : Fin 4)))
  else if h1 : u.2.val = 1 then
    (if h : 0 < u.1.val then
      ((⟨u.1.val - 1, by have := u.1.isLt; omega⟩ : Fin M), (3 : Fin 4))
     else u)
  else
    (if u.1.val = 0 then (u.1, (0 : Fin 4)) else (u.1, (1 : Fin 4)))

lemma next42_p1 (M d : ℕ) (hdM : d < M) (i : Fin M) :
    next42 M d hdM (i, (0 : Fin 4)) = (i, (2 : Fin 4)) := by
  simp [next42]

lemma next42_q1_lt (M d : ℕ) (hdM : d < M) (i : Fin M) (h : i.val < d) :
    next42 M d hdM (i, (2 : Fin 4)) =
      ((⟨i.val + 1, by have := i.isLt; omega⟩ : Fin M), (0 : Fin 4)) := by
  simp [next42, h]

lemma next42_q1_ge (M d : ℕ) (hdM : d < M) (i : Fin M) (h : ¬ i.val < d) :
    next42 M d hdM (i, (2 : Fin 4)) = (i, (1 : Fin 4)) := by
  simp [next42, h]

lemma next42_p2 (M d : ℕ) (hdM : d < M) (i : Fin M) (h : 0 < i.val) :
    next42 M d hdM (i, (1 : Fin 4)) =
      ((⟨i.val - 1, by have := i.isLt; omega⟩ : Fin M), (3 : Fin 4)) := by
  simp [next42, h]

lemma next42_q2_zero (M d : ℕ) (hdM : d < M) (i : Fin M) (h : i.val = 0) :
    next42 M d hdM (i, (3 : Fin 4)) = (i, (0 : Fin 4)) := by
  simp [next42, h]

lemma next42_q2_pos (M d : ℕ) (hdM : d < M) (i : Fin M) (h : i.val ≠ 0) :
    next42 M d hdM (i, (3 : Fin 4)) = (i, (1 : Fin 4)) := by
  simp [next42, h]

end XLadder

namespace XLadder

noncomputable def v042 (M d : ℕ) (hdM : d < M) : V M :=
  ((⟨0, by omega⟩ : Fin M), (0 : Fin 4))


end XLadder

namespace XLadder

lemma iter42_forward_comb (M d : ℕ) (hdM : d < M) (hd1 : 1 ≤ d)
    (s : ℕ) (hs : s ≤ d) :
    iter (next42 M d hdM) (2 * s) (v042 M d hdM) =
      (((⟨s, by have := hdM; omega⟩ : Fin M)), (0 : Fin 4)) ∧
    iter (next42 M d hdM) (2 * s + 1) (v042 M d hdM) =
      (((⟨s, by have := hdM; omega⟩ : Fin M)), (2 : Fin 4)) := by
  induction s with
  | zero =>
    constructor
    · exact Prod.ext (Fin.ext rfl) rfl
    · have hf : next42 M d hdM (v042 M d hdM) =
          (((⟨0, by have := hdM; omega⟩ : Fin M)), (2 : Fin 4)) := by
        change next42 M d hdM ((⟨0, by omega⟩ : Fin M), (0 : Fin 4)) = _
        rw [next42_p1]
      simpa using hf
  | succ s ih =>
    have hs' : s ≤ d := by omega
    obtain ⟨ihp, ihq⟩ := ih hs'
    have hsd : s < d := by omega
    have hqstep := next42_q1_lt M d hdM (⟨s, by have := hdM; omega⟩ : Fin M) hsd
    have hprev : iter (next42 M d hdM) (2 * (s + 1)) (v042 M d hdM) =
        (((⟨s + 1, by have := hdM; omega⟩ : Fin M)), (0 : Fin 4)) := by
      rw [show 2 * (s + 1) = (2 * s + 1) + 1 by omega, iter_succ, ihq, hqstep]
    constructor
    · exact hprev
    · rw [show 2 * (s + 1) + 1 = (2 * (s + 1)) + 1 by omega, iter_succ, hprev,
        next42_p1]

lemma iter42_p2d (M d : ℕ) (hdM : d < M) (hd1 : 1 ≤ d) :
    iter (next42 M d hdM) (2 * d + 2) (v042 M d hdM) =
      (((⟨d, hdM⟩ : Fin M)), (1 : Fin 4)) := by
  have h := (iter42_forward_comb M d hdM hd1 d le_rfl).2
  rw [show 2 * d + 2 = (2 * d + 1) + 1 by omega, iter_succ, h]
  have hnext := next42_q1_ge M d hdM (⟨d, hdM⟩ : Fin M) (by simp)
  rw [hnext]

lemma iter42_backward_comb (M d : ℕ) (hdM : d < M) (hd1 : 1 ≤ d)
    (s : ℕ) (hs : s ≤ d - 1) :
    iter (next42 M d hdM) (2 * d + 3 + 2 * s) (v042 M d hdM) =
      (((⟨d - 1 - s, by have := hdM; omega⟩ : Fin M)), (3 : Fin 4)) ∧
    (s < d - 1 → iter (next42 M d hdM) (2 * d + 4 + 2 * s) (v042 M d hdM) =
      (((⟨d - 1 - s, by have := hdM; omega⟩ : Fin M)), (1 : Fin 4))) := by
  induction s with
  | zero =>
    have hq0 : iter (next42 M d hdM) (2 * d + 3 + 2 * 0) (v042 M d hdM) =
        (((⟨d - 1 - 0, by have := hdM; omega⟩ : Fin M)), (3 : Fin 4)) := by
      rw [show 2 * d + 3 + 2 * 0 = (2 * d + 2) + 1 by omega, iter_succ,
        iter42_p2d M d hdM hd1]
      have hnext := next42_p2 M d hdM (⟨d, hdM⟩ : Fin M) (by simp only [Fin.val_mk]; omega)
      rw [hnext]
      exact Prod.ext (Fin.ext (by simp only [Fin.val_mk]; omega)) rfl
    constructor
    · exact hq0
    · intro hlt
      rw [show 2 * d + 4 + 2 * 0 = (2 * d + 3 + 2 * 0) + 1 by omega, iter_succ, hq0]
      have hnext := next42_q2_pos M d hdM
        (⟨d - 1 - 0, by have := hdM; omega⟩ : Fin M) (by simp only [Fin.val_mk]; omega)
      rw [hnext]
  | succ s ih =>
    have hs' : s ≤ d - 1 := by omega
    have ihq := (ih hs').1
    have hslt : s < d - 1 := by omega
    have ihp := (ih hs').2 hslt
    have hblock1 : 0 < d - 1 - s := by omega
    have hqnext : iter (next42 M d hdM) (2 * d + 3 + 2 * (s + 1)) (v042 M d hdM) =
        (((⟨d - 1 - (s + 1), by have := hdM; omega⟩ : Fin M)), (3 : Fin 4)) := by
      rw [show 2 * d + 3 + 2 * (s + 1) = (2 * d + 4 + 2 * s) + 1 by omega,
        iter_succ, ihp]
      have hnext := next42_p2 M d hdM
        (⟨d - 1 - s, by have := hdM; omega⟩ : Fin M) hblock1
      rw [hnext]
      exact Prod.ext (Fin.ext (by simp only [Fin.val_mk]; omega)) rfl
    constructor
    · exact hqnext
    · intro hlt
      rw [show 2 * d + 4 + 2 * (s + 1) = (2 * d + 3 + 2 * (s + 1)) + 1 by omega,
        iter_succ, hqnext]
      have hblock2 : d - 1 - (s + 1) ≠ 0 := by omega
      have hnext := next42_q2_pos M d hdM
        (⟨d - 1 - (s + 1), by have := hdM; omega⟩ : Fin M) hblock2
      rw [hnext]

end XLadder

namespace XLadder

lemma iter42_fwd_formula (M d : ℕ) (hdM : d < M) (hd1 : 1 ≤ d) (n : ℕ)
    (hn : n ≤ 2 * d + 1) :
    (n % 2 = 0 ∧ iter (next42 M d hdM) n (v042 M d hdM) =
      (((⟨n / 2, by have := hdM; omega⟩ : Fin M)), (0 : Fin 4))) ∨
    (n % 2 = 1 ∧ iter (next42 M d hdM) n (v042 M d hdM) =
      (((⟨n / 2, by have := hdM; omega⟩ : Fin M)), (2 : Fin 4))) := by
  have hdm := Nat.div_add_mod n 2
  have hmlt := Nat.mod_lt n (by decide : 0 < 2)
  have hle : n / 2 ≤ d := by omega
  have hc := iter42_forward_comb M d hdM hd1 (n / 2) hle
  by_cases h0 : n % 2 = 0
  · left
    refine ⟨h0, ?_⟩
    have heq : n = 2 * (n / 2) := by omega
    calc iter (next42 M d hdM) n (v042 M d hdM)
        = iter (next42 M d hdM) (2 * (n / 2)) (v042 M d hdM) :=
          (congrArg (fun m => iter (next42 M d hdM) m (v042 M d hdM)) heq.symm).symm
      _ = (((⟨n / 2, by have := hdM; omega⟩ : Fin M)), (0 : Fin 4)) := hc.1
  · right
    have h1 : n % 2 = 1 := by omega
    refine ⟨h1, ?_⟩
    have heq : n = 2 * (n / 2) + 1 := by omega
    calc iter (next42 M d hdM) n (v042 M d hdM)
        = iter (next42 M d hdM) (2 * (n / 2) + 1) (v042 M d hdM) :=
          (congrArg (fun m => iter (next42 M d hdM) m (v042 M d hdM)) heq.symm).symm
      _ = (((⟨n / 2, by have := hdM; omega⟩ : Fin M)), (2 : Fin 4)) := hc.2

lemma iter42_back_formula (M d : ℕ) (hdM : d < M) (hd1 : 1 ≤ d) (n : ℕ)
    (hn1 : 2 * d + 3 ≤ n) (hn2 : n < 4 * d + 2) :
    let r := n - (2 * d + 3)
    (r % 2 = 0 ∧ iter (next42 M d hdM) n (v042 M d hdM) =
      (((⟨d - 1 - r / 2, by omega⟩ : Fin M)), (3 : Fin 4))) ∨
    (r % 2 = 1 ∧ iter (next42 M d hdM) n (v042 M d hdM) =
      (((⟨d - 1 - r / 2, by omega⟩ : Fin M)), (1 : Fin 4))) := by
  intro r
  have hdm : r = 2 * (r / 2) + r % 2 := by
    have := Nat.div_add_mod r 2
    omega
  have hmlt := Nat.mod_lt r (by decide : 0 < 2)
  have hrle : r ≤ 2 * (d - 1) := by omega
  have hle : r / 2 ≤ d - 1 := by omega
  have hc := iter42_backward_comb M d hdM hd1 (r / 2) hle
  by_cases h0 : r % 2 = 0
  · left
    refine ⟨h0, ?_⟩
    have heq : n = 2 * d + 3 + 2 * (r / 2) := by omega
    calc iter (next42 M d hdM) n (v042 M d hdM)
        = iter (next42 M d hdM) (2 * d + 3 + 2 * (r / 2)) (v042 M d hdM) :=
          (congrArg (fun m => iter (next42 M d hdM) m (v042 M d hdM)) heq.symm).symm
      _ = (((⟨d - 1 - r / 2, by omega⟩ : Fin M)), (3 : Fin 4)) := hc.1
  · right
    have h1 : r % 2 = 1 := by omega
    refine ⟨h1, ?_⟩
    have hslt : r / 2 < d - 1 := by omega
    have heq : n = 2 * d + 4 + 2 * (r / 2) := by omega
    calc iter (next42 M d hdM) n (v042 M d hdM)
        = iter (next42 M d hdM) (2 * d + 4 + 2 * (r / 2)) (v042 M d hdM) :=
          (congrArg (fun m => iter (next42 M d hdM) m (v042 M d hdM)) heq.symm).symm
      _ = (((⟨d - 1 - r / 2, by omega⟩ : Fin M)), (1 : Fin 4)) := hc.2 hslt

end XLadder

namespace XLadder

lemma iter42_period (M d : ℕ) (hdM : d < M) (hd1 : 1 ≤ d) :
    iter (next42 M d hdM) (4 * d + 2) (v042 M d hdM) = v042 M d hdM := by
  have hq := (iter42_backward_comb M d hdM hd1 (d - 1) (by omega)).1
  have hq2 : iter (next42 M d hdM) (4 * d + 1) (v042 M d hdM) =
      (((⟨0, by omega⟩ : Fin M)), (3 : Fin 4)) := by
    have hstep : 4 * d + 1 = 2 * d + 3 + 2 * (d - 1) := by omega
    calc iter (next42 M d hdM) (4 * d + 1) (v042 M d hdM)
        = iter (next42 M d hdM) (2 * d + 3 + 2 * (d - 1)) (v042 M d hdM) :=
          congrArg (fun m => iter (next42 M d hdM) m (v042 M d hdM)) hstep
      _ = (((⟨d - 1 - (d - 1), by omega⟩ : Fin M)), (3 : Fin 4)) := hq
      _ = (((⟨0, by omega⟩ : Fin M)), (3 : Fin 4)) := by
          exact Prod.ext (Fin.ext (by simp only [Fin.val_mk]; omega)) rfl
  have hnext := next42_q2_zero M d hdM (⟨0, by omega⟩ : Fin M) rfl
  rw [show 4 * d + 2 = (4 * d + 1) + 1 by omega, iter_succ, hq2, hnext]
  exact Prod.ext (Fin.ext rfl) rfl

lemma iter42_turn_formula (M d : ℕ) (hdM : d < M) (hd1 : 1 ≤ d) (n : ℕ)
    (hn : n = 2 * d + 2) :
    iter (next42 M d hdM) n (v042 M d hdM) =
      (((⟨d, hdM⟩ : Fin M)), (1 : Fin 4)) := by
  calc iter (next42 M d hdM) n (v042 M d hdM)
      = iter (next42 M d hdM) (2 * d + 2) (v042 M d hdM) :=
        congrArg (fun m => iter (next42 M d hdM) m (v042 M d hdM)) hn
    _ = (((⟨d, hdM⟩ : Fin M)), (1 : Fin 4)) := iter42_p2d M d hdM hd1

lemma val_eqs_of_eq {M : ℕ} {u v : V M} (h : u = v) :
    u.1.val = v.1.val ∧ u.2.val = v.2.val := by
  constructor
  · exact congrArg (fun w : V M => w.1.val) h
  · exact congrArg (fun w : V M => w.2.val) h

lemma iter42_distinct (M d : ℕ) (hdM : d < M) (hd1 : 1 ≤ d) :
    ∀ i j : ℕ, i < 4 * d + 2 → j < 4 * d + 2 → i < j →
      iter (next42 M d hdM) i (v042 M d hdM) ≠
        iter (next42 M d hdM) j (v042 M d hdM) := by
  intro i j hi hj hij hEq
  have hdi := Nat.div_add_mod i 2
  have hdj := Nat.div_add_mod j 2
  have hmi := Nat.mod_lt i (by decide : 0 < 2)
  have hmj := Nat.mod_lt j (by decide : 0 < 2)
  have hri := Nat.div_add_mod (i - (2 * d + 3)) 2
  have hrj := Nat.div_add_mod (j - (2 * d + 3)) 2
  have hrmi := Nat.mod_lt (i - (2 * d + 3)) (by decide : 0 < 2)
  have hrmj := Nat.mod_lt (j - (2 * d + 3)) (by decide : 0 < 2)
  by_cases hiF : i ≤ 2 * d + 1
  · have hi_form := iter42_fwd_formula M d hdM hd1 i hiF
    by_cases hjF : j ≤ 2 * d + 1
    · have hj_form := iter42_fwd_formula M d hdM hd1 j hjF
      rcases hi_form with ⟨hi0, hiV⟩ | ⟨hi1, hiV⟩ <;>
      rcases hj_form with ⟨hj0, hjV⟩ | ⟨hj1, hjV⟩
      all_goals
        have hv := val_eqs_of_eq hEq
        rw [hiV, hjV] at hv
        rcases hv with ⟨hb, ha⟩
        simp only [Prod.fst, Prod.snd, Fin.val_mk] at hb ha
        omega
    · by_cases hjT : j = 2 * d + 2
      · have hjV := iter42_turn_formula M d hdM hd1 j hjT
        rcases hi_form with ⟨hi0, hiV⟩ | ⟨hi1, hiV⟩
        all_goals
          have hv := val_eqs_of_eq hEq
          rw [hiV, hjV] at hv
          rcases hv with ⟨hb, ha⟩
          simp only [Prod.fst, Prod.snd, Fin.val_mk] at hb ha
          omega
      · have hjB : 2 * d + 3 ≤ j := by omega
        have hj_form := iter42_back_formula M d hdM hd1 j hjB hj
        rcases hi_form with ⟨hi0, hiV⟩ | ⟨hi1, hiV⟩ <;>
        rcases hj_form with ⟨hj0, hjV⟩ | ⟨hj1, hjV⟩
        all_goals
          have hv := val_eqs_of_eq hEq
          rw [hiV, hjV] at hv
          rcases hv with ⟨hb, ha⟩
          simp only [Prod.fst, Prod.snd, Fin.val_mk] at hb ha
          omega
  · by_cases hiT : i = 2 * d + 2
    · have hiV := iter42_turn_formula M d hdM hd1 i hiT
      have hjB : 2 * d + 3 ≤ j := by omega
      have hj_form := iter42_back_formula M d hdM hd1 j hjB hj
      rcases hj_form with ⟨hj0, hjV⟩ | ⟨hj1, hjV⟩
      all_goals
        have hv := val_eqs_of_eq hEq
        rw [hiV, hjV] at hv
        rcases hv with ⟨hb, ha⟩
        simp only [Prod.fst, Prod.snd, Fin.val_mk] at hb ha
        omega
    · have hiB : 2 * d + 3 ≤ i := by omega
      have hi_form := iter42_back_formula M d hdM hd1 i hiB hi
      by_cases hjB : 2 * d + 3 ≤ j
      · have hj_form := iter42_back_formula M d hdM hd1 j hjB hj
        rcases hi_form with ⟨hi0, hiV⟩ | ⟨hi1, hiV⟩ <;>
        rcases hj_form with ⟨hj0, hjV⟩ | ⟨hj1, hjV⟩
        all_goals
          have hv := val_eqs_of_eq hEq
          rw [hiV, hjV] at hv
          rcases hv with ⟨hb, ha⟩
          simp only [Prod.fst, Prod.snd, Fin.val_mk] at hb ha
          omega
      · omega

end XLadder

namespace XLadder

lemma adj_p2_q2_prev (M : ℕ) {i j : Fin M} (h : i.val = j.val + 1) :
    Adj M (i, (1 : Fin 4)) (j, (3 : Fin 4)) :=
  Adj_symm M _ _ (adj_wire2_rev M (i := i) (j := j) h)

lemma exists_cycle42 (M d : ℕ) (hd1 : 1 ≤ d) (hdMle : d ≤ M - 1) :
    ∃ c : ZMod (4 * d + 2) → V M, Cyc M (4 * d + 2) c := by
  haveI : NeZero (4 * d + 2) := ⟨by omega⟩
  have hdM : d < M := by omega
  refine ⟨fun x => iter (next42 M d hdM) x.val (v042 M d hdM), ?_⟩
  apply cyc_of_orbit (hk := by omega) (f := next42 M d hdM) (v0 := v042 M d hdM)
  · exact iter42_period M d hdM hd1
  · exact iter42_distinct M d hdM hd1
  · intro n hn
    rw [iter_succ]
    by_cases hF : n ≤ 2 * d + 1
    · have hform := iter42_fwd_formula M d hdM hd1 n hF
      rcases hform with ⟨h0, hV⟩ | ⟨h1, hV⟩
      · rw [hV]
        rw [next42_p1 M d hdM]
        exact adj_p1_q1 M _
      · rw [hV]
        by_cases hs : n / 2 < d
        · rw [next42_q1_lt M d hdM _ hs]
          exact adj_wire1 M (i := (⟨n / 2, by have := hdM; omega⟩ : Fin M))
            (j := (⟨n / 2 + 1, by have := hdM; omega⟩ : Fin M))
            (by simp only [Fin.val_mk])
        · have hseq : n / 2 = d := by omega
          rw [next42_q1_ge M d hdM _ (by omega)]
          -- goal Adj ((block d),2) ((block d),1)
          have hblk : (⟨n / 2, by have := hdM; omega⟩ : Fin M) = ⟨d, hdM⟩ := Fin.ext hseq
          rw [hblk]
          exact adj_q1_p2 M _
    · by_cases hT : n = 2 * d + 2
      · have hV := iter42_turn_formula M d hdM hd1 n hT
        rw [hV]
        rw [next42_p2 M d hdM (⟨d, hdM⟩ : Fin M) (by simp only [Fin.val_mk]; omega)]
        exact adj_p2_q2_prev M (i := ⟨d, hdM⟩)
          (j := (⟨d - 1, by have := hdM; omega⟩ : Fin M)) (by simp only [Fin.val_mk]; omega)
      · have hB : 2 * d + 3 ≤ n := by omega
        have hform := iter42_back_formula M d hdM hd1 n hB hn
        rcases hform with ⟨h0, hV⟩ | ⟨h1, hV⟩
        · rw [hV]
          by_cases hi0 : d - 1 - (n - (2 * d + 3)) / 2 = 0
          · rw [next42_q2_zero M d hdM _ hi0]
            -- next is (block,0) same block; regardless block is 0? adj_q2_p1 same block works for any i? Wait q2^i -> p1^i is not edge unless? Rule q2^i with i>0 -> p2^i; with i=0 -> p1^0. Here i=0 so block is 0. adj_q2_p1 M block works any block actually block edge q2-p1 exists in every block! Wait K2,2 has p1-q2 edge; adj_q2_p1 works all blocks. So no need hi0? But rule for i=0 returns local0; okay.
            exact adj_q2_p1 M _
          · rw [next42_q2_pos M d hdM _ (by simp only [Fin.val_mk]; omega)]
            exact adj_q2_p2 M _
        · rw [hV]
          have hpos : 0 < d - 1 - (n - (2 * d + 3)) / 2 := by omega
          rw [next42_p2 M d hdM _ hpos]
          exact adj_p2_q2_prev M
            (i := (((⟨d - 1 - (n - (2 * d + 3)) / 2, by omega⟩ : Fin M))))
            (j := (((⟨d - 1 - (n - (2 * d + 3)) / 2 - 1, by omega⟩ : Fin M))))
            (by simp only [Fin.val_mk]; omega)

end XLadder

namespace XLadder

noncomputable def next43 (M d : ℕ) (hdM : d < M) (u : V M) : V M :=
  if h0 : u.2.val = 0 then (u.1, (2 : Fin 4))
  else if h2 : u.2.val = 2 then
    (if h : u.1.val < d then
      ((⟨u.1.val + 1, by have := u.1.isLt; omega⟩ : Fin M), (0 : Fin 4))
     else (u.1, (1 : Fin 4)))
  else if h1 : u.2.val = 1 then
    (if h : u.1.val = 0 then (u.1, (0 : Fin 4))
     else ((⟨u.1.val - 1, by have := u.1.isLt; omega⟩ : Fin M), (3 : Fin 4)))
  else (u.1, (1 : Fin 4))

lemma next43_p1 (M d : ℕ) (hdM : d < M) (i : Fin M) :
    next43 M d hdM (i, (0 : Fin 4)) = (i, (2 : Fin 4)) := by simp [next43]

lemma next43_q1_lt (M d : ℕ) (hdM : d < M) (i : Fin M) (h : i.val < d) :
    next43 M d hdM (i, (2 : Fin 4)) =
      ((⟨i.val + 1, by have := i.isLt; omega⟩ : Fin M), (0 : Fin 4)) := by
  simp [next43, h]

lemma next43_q1_ge (M d : ℕ) (hdM : d < M) (i : Fin M) (h : ¬ i.val < d) :
    next43 M d hdM (i, (2 : Fin 4)) = (i, (1 : Fin 4)) := by
  simp [next43, h]

lemma next43_p2_zero (M d : ℕ) (hdM : d < M) (i : Fin M) (h : i.val = 0) :
    next43 M d hdM (i, (1 : Fin 4)) = (i, (0 : Fin 4)) := by
  simp [next43, h]

lemma next43_p2_pos (M d : ℕ) (hdM : d < M) (i : Fin M) (h : i.val ≠ 0) :
    next43 M d hdM (i, (1 : Fin 4)) =
      ((⟨i.val - 1, by have := i.isLt; omega⟩ : Fin M), (3 : Fin 4)) := by
  simp [next43, h]

lemma next43_q2 (M d : ℕ) (hdM : d < M) (i : Fin M) :
    next43 M d hdM (i, (3 : Fin 4)) = (i, (1 : Fin 4)) := by
  simp [next43]

noncomputable def v043 (M d : ℕ) (hdM : d < M) : V M :=
  ((⟨0, by omega⟩ : Fin M), (1 : Fin 4))

lemma iter43_forward_comb (M d : ℕ) (hdM : d < M) (hd1 : 1 ≤ d)
    (s : ℕ) (hs : s ≤ d) :
    iter (next43 M d hdM) (2 * s + 1) (v043 M d hdM) =
      (((⟨s, by have := hdM; omega⟩ : Fin M)), (0 : Fin 4)) ∧
    iter (next43 M d hdM) (2 * s + 2) (v043 M d hdM) =
      (((⟨s, by have := hdM; omega⟩ : Fin M)), (2 : Fin 4)) := by
  induction s with
  | zero =>
    constructor
    · have h := next43_p2_zero M d hdM (⟨0, by have := hdM; omega⟩ : Fin M) rfl
      simpa [v043] using h
    · have hq : iter (next43 M d hdM) (2 * 0 + 1) (v043 M d hdM) =
          (((⟨0, by have := hdM; omega⟩ : Fin M)), (0 : Fin 4)) := by
        have h := next43_p2_zero M d hdM (⟨0, by have := hdM; omega⟩ : Fin M) rfl
        simpa [v043] using h
      rw [show 2 * 0 + 2 = (2 * 0 + 1) + 1 by omega, iter_succ, hq, next43_p1]
  | succ s ih =>
    have hs' : s ≤ d := by omega
    obtain ⟨ihp, ihq⟩ := ih hs'
    have hsd : s < d := by omega
    have hqstep := next43_q1_lt M d hdM (⟨s, by have := hdM; omega⟩ : Fin M) hsd
    have hprev : iter (next43 M d hdM) (2 * (s + 1) + 1) (v043 M d hdM) =
        (((⟨s + 1, by have := hdM; omega⟩ : Fin M)), (0 : Fin 4)) := by
      rw [show 2 * (s + 1) + 1 = (2 * s + 2) + 1 by omega, iter_succ, ihq, hqstep]
    constructor
    · exact hprev
    · rw [show 2 * (s + 1) + 2 = (2 * (s + 1) + 1) + 1 by omega, iter_succ, hprev,
        next43_p1]

lemma iter43_p2d (M d : ℕ) (hdM : d < M) (hd1 : 1 ≤ d) :
    iter (next43 M d hdM) (2 * d + 3) (v043 M d hdM) =
      (((⟨d, hdM⟩ : Fin M)), (1 : Fin 4)) := by
  have h := (iter43_forward_comb M d hdM hd1 d le_rfl).2
  rw [show 2 * d + 3 = (2 * d + 2) + 1 by omega, iter_succ, h]
  have hnext := next43_q1_ge M d hdM (⟨d, hdM⟩ : Fin M) (by simp)
  rw [hnext]

lemma iter43_backward_comb (M d : ℕ) (hdM : d < M) (hd1 : 1 ≤ d)
    (s : ℕ) (hs : s ≤ d - 1) :
    iter (next43 M d hdM) (2 * d + 4 + 2 * s) (v043 M d hdM) =
      (((⟨d - 1 - s, by have := hdM; omega⟩ : Fin M)), (3 : Fin 4)) ∧
    (s < d - 1 → iter (next43 M d hdM) (2 * d + 5 + 2 * s) (v043 M d hdM) =
      (((⟨d - 1 - s, by have := hdM; omega⟩ : Fin M)), (1 : Fin 4))) := by
  induction s with
  | zero =>
    have hq0 : iter (next43 M d hdM) (2 * d + 4 + 2 * 0) (v043 M d hdM) =
        (((⟨d - 1 - 0, by have := hdM; omega⟩ : Fin M)), (3 : Fin 4)) := by
      rw [show 2 * d + 4 + 2 * 0 = (2 * d + 3) + 1 by omega, iter_succ,
        iter43_p2d M d hdM hd1]
      have hnext := next43_p2_pos M d hdM (⟨d, hdM⟩ : Fin M) (by simp only [Fin.val_mk]; omega)
      rw [hnext]
      exact Prod.ext (Fin.ext (by simp only [Fin.val_mk]; omega)) rfl
    constructor
    · exact hq0
    · intro hlt
      rw [show 2 * d + 5 + 2 * 0 = (2 * d + 4 + 2 * 0) + 1 by omega, iter_succ, hq0]
      have hnext := next43_q2 M d hdM
        (⟨d - 1 - 0, by have := hdM; omega⟩ : Fin M)
      rw [hnext]
  | succ s ih =>
    have hs' : s ≤ d - 1 := by omega
    have ihq := (ih hs').1
    have hslt : s < d - 1 := by omega
    have ihp := (ih hs').2 hslt
    have hblock1 : 0 < d - 1 - s := by omega
    have hqnext : iter (next43 M d hdM) (2 * d + 4 + 2 * (s + 1)) (v043 M d hdM) =
        (((⟨d - 1 - (s + 1), by have := hdM; omega⟩ : Fin M)), (3 : Fin 4)) := by
      rw [show 2 * d + 4 + 2 * (s + 1) = (2 * d + 5 + 2 * s) + 1 by omega,
        iter_succ, ihp]
      have hnext := next43_p2_pos M d hdM
        (⟨d - 1 - s, by have := hdM; omega⟩ : Fin M) (by simp only [Fin.val_mk]; omega)
      rw [hnext]
      exact Prod.ext (Fin.ext (by simp only [Fin.val_mk]; omega)) rfl
    constructor
    · exact hqnext
    · intro hlt
      rw [show 2 * d + 5 + 2 * (s + 1) = (2 * d + 4 + 2 * (s + 1)) + 1 by omega,
        iter_succ, hqnext]
      have hnext := next43_q2 M d hdM
        (⟨d - 1 - (s + 1), by have := hdM; omega⟩ : Fin M)
      rw [hnext]

end XLadder

namespace XLadder

lemma iter43_period (M d : ℕ) (hdM : d < M) (hd1 : 1 ≤ d) :
    iter (next43 M d hdM) (4 * d + 3) (v043 M d hdM) = v043 M d hdM := by
  have hq := (iter43_backward_comb M d hdM hd1 (d - 1) (by omega)).1
  have hq2 : iter (next43 M d hdM) (4 * d + 2) (v043 M d hdM) =
      (((⟨0, by omega⟩ : Fin M)), (3 : Fin 4)) := by
    have hstep : 4 * d + 2 = 2 * d + 4 + 2 * (d - 1) := by omega
    calc iter (next43 M d hdM) (4 * d + 2) (v043 M d hdM)
        = iter (next43 M d hdM) (2 * d + 4 + 2 * (d - 1)) (v043 M d hdM) :=
          congrArg (fun m => iter (next43 M d hdM) m (v043 M d hdM)) hstep
      _ = (((⟨d - 1 - (d - 1), by omega⟩ : Fin M)), (3 : Fin 4)) := hq
      _ = (((⟨0, by omega⟩ : Fin M)), (3 : Fin 4)) := by
          exact Prod.ext (Fin.ext (by simp only [Fin.val_mk]; omega)) rfl
  have hnext := next43_q2 M d hdM (⟨0, by omega⟩ : Fin M)
  rw [show 4 * d + 3 = (4 * d + 2) + 1 by omega, iter_succ, hq2, hnext]
  exact Prod.ext (Fin.ext rfl) rfl

lemma iter43_turn_formula (M d : ℕ) (hdM : d < M) (hd1 : 1 ≤ d) (n : ℕ)
    (hn : n = 2 * d + 3) :
    iter (next43 M d hdM) n (v043 M d hdM) =
      (((⟨d, hdM⟩ : Fin M)), (1 : Fin 4)) := by
  calc iter (next43 M d hdM) n (v043 M d hdM)
      = iter (next43 M d hdM) (2 * d + 3) (v043 M d hdM) :=
        congrArg (fun m => iter (next43 M d hdM) m (v043 M d hdM)) hn
    _ = (((⟨d, hdM⟩ : Fin M)), (1 : Fin 4)) := iter43_p2d M d hdM hd1

lemma iter43_fwd_formula (M d : ℕ) (hdM : d < M) (hd1 : 1 ≤ d) (n : ℕ)
    (hn1 : 1 ≤ n) (hn2 : n ≤ 2 * d + 2) :
    let m := n - 1
    (m % 2 = 0 ∧ iter (next43 M d hdM) n (v043 M d hdM) =
      (((⟨m / 2, by have := hdM; omega⟩ : Fin M)), (0 : Fin 4))) ∨
    (m % 2 = 1 ∧ iter (next43 M d hdM) n (v043 M d hdM) =
      (((⟨m / 2, by have := hdM; omega⟩ : Fin M)), (2 : Fin 4))) := by
  intro m
  have hdm : m = 2 * (m / 2) + m % 2 := by
    have := Nat.div_add_mod m 2
    omega
  have hmlt := Nat.mod_lt m (by decide : 0 < 2)
  have hle : m / 2 ≤ d := by omega
  have hc := iter43_forward_comb M d hdM hd1 (m / 2) hle
  by_cases h0 : m % 2 = 0
  · left
    refine ⟨h0, ?_⟩
    have heq : n = 2 * (m / 2) + 1 := by omega
    calc iter (next43 M d hdM) n (v043 M d hdM)
        = iter (next43 M d hdM) (2 * (m / 2) + 1) (v043 M d hdM) :=
          congrArg (fun q => iter (next43 M d hdM) q (v043 M d hdM)) heq
      _ = (((⟨m / 2, by have := hdM; omega⟩ : Fin M)), (0 : Fin 4)) := hc.1
  · right
    have h1 : m % 2 = 1 := by omega
    refine ⟨h1, ?_⟩
    have heq : n = 2 * (m / 2) + 2 := by omega
    calc iter (next43 M d hdM) n (v043 M d hdM)
        = iter (next43 M d hdM) (2 * (m / 2) + 2) (v043 M d hdM) :=
          congrArg (fun q => iter (next43 M d hdM) q (v043 M d hdM)) heq
      _ = (((⟨m / 2, by have := hdM; omega⟩ : Fin M)), (2 : Fin 4)) := hc.2

lemma iter43_back_formula (M d : ℕ) (hdM : d < M) (hd1 : 1 ≤ d) (n : ℕ)
    (hn1 : 2 * d + 4 ≤ n) (hn2 : n < 4 * d + 3) :
    let r := n - (2 * d + 4)
    (r % 2 = 0 ∧ iter (next43 M d hdM) n (v043 M d hdM) =
      (((⟨d - 1 - r / 2, by omega⟩ : Fin M)), (3 : Fin 4))) ∨
    (r % 2 = 1 ∧ iter (next43 M d hdM) n (v043 M d hdM) =
      (((⟨d - 1 - r / 2, by omega⟩ : Fin M)), (1 : Fin 4))) := by
  intro r
  have hdm : r = 2 * (r / 2) + r % 2 := by
    have := Nat.div_add_mod r 2
    omega
  have hmlt := Nat.mod_lt r (by decide : 0 < 2)
  have hrle : r ≤ 2 * (d - 1) := by omega
  have hle : r / 2 ≤ d - 1 := by omega
  have hc := iter43_backward_comb M d hdM hd1 (r / 2) hle
  by_cases h0 : r % 2 = 0
  · left
    refine ⟨h0, ?_⟩
    have heq : n = 2 * d + 4 + 2 * (r / 2) := by omega
    calc iter (next43 M d hdM) n (v043 M d hdM)
        = iter (next43 M d hdM) (2 * d + 4 + 2 * (r / 2)) (v043 M d hdM) :=
          congrArg (fun q => iter (next43 M d hdM) q (v043 M d hdM)) heq
      _ = (((⟨d - 1 - r / 2, by omega⟩ : Fin M)), (3 : Fin 4)) := hc.1
  · right
    have h1 : r % 2 = 1 := by omega
    refine ⟨h1, ?_⟩
    have hslt : r / 2 < d - 1 := by omega
    have heq : n = 2 * d + 5 + 2 * (r / 2) := by omega
    calc iter (next43 M d hdM) n (v043 M d hdM)
        = iter (next43 M d hdM) (2 * d + 5 + 2 * (r / 2)) (v043 M d hdM) :=
          congrArg (fun q => iter (next43 M d hdM) q (v043 M d hdM)) heq
      _ = (((⟨d - 1 - r / 2, by omega⟩ : Fin M)), (1 : Fin 4)) := hc.2 hslt

end XLadder

namespace XLadder

lemma iter43_distinct (M d : ℕ) (hdM : d < M) (hd1 : 1 ≤ d) :
    ∀ i j : ℕ, i < 4 * d + 3 → j < 4 * d + 3 → i < j →
      iter (next43 M d hdM) i (v043 M d hdM) ≠
        iter (next43 M d hdM) j (v043 M d hdM) := by
  intro i j hi hj hij hEq
  have hmdi := Nat.div_add_mod (i - 1) 2
  have hmdj := Nat.div_add_mod (j - 1) 2
  have hmmi := Nat.mod_lt (i - 1) (by decide : 0 < 2)
  have hmmj := Nat.mod_lt (j - 1) (by decide : 0 < 2)
  have hri := Nat.div_add_mod (i - (2 * d + 4)) 2
  have hrj := Nat.div_add_mod (j - (2 * d + 4)) 2
  have hrmi := Nat.mod_lt (i - (2 * d + 4)) (by decide : 0 < 2)
  have hrmj := Nat.mod_lt (j - (2 * d + 4)) (by decide : 0 < 2)
  by_cases hi0 : i = 0
  · have hiV : iter (next43 M d hdM) i (v043 M d hdM) =
        (((⟨0, by omega⟩ : Fin M)), (1 : Fin 4)) := by
      have hv : v043 M d hdM = (((⟨0, by omega⟩ : Fin M)), (1 : Fin 4)) := rfl
      calc iter (next43 M d hdM) i (v043 M d hdM)
          = iter (next43 M d hdM) 0 (v043 M d hdM) :=
            congrArg (fun q => iter (next43 M d hdM) q (v043 M d hdM)) hi0
        _ = (((⟨0, by omega⟩ : Fin M)), (1 : Fin 4)) := hv
    by_cases hjF : j ≤ 2 * d + 2
    · have hj_form := iter43_fwd_formula M d hdM hd1 j (by omega) hjF
      rcases hj_form with ⟨hj0, hjV⟩ | ⟨hj1, hjV⟩
      all_goals
        have hv := val_eqs_of_eq hEq
        rw [hiV, hjV] at hv
        rcases hv with ⟨hb, ha⟩
        simp only [Prod.fst, Prod.snd, Fin.val_mk] at hb ha
        omega
    · by_cases hjT : j = 2 * d + 3
      · have hjV := iter43_turn_formula M d hdM hd1 j hjT
        have hv := val_eqs_of_eq hEq
        rw [hiV, hjV] at hv
        rcases hv with ⟨hb, ha⟩
        simp only [Prod.fst, Prod.snd, Fin.val_mk] at hb ha
        omega
      · have hjB : 2 * d + 4 ≤ j := by omega
        have hj_form := iter43_back_formula M d hdM hd1 j hjB hj
        rcases hj_form with ⟨hj0, hjV⟩ | ⟨hj1, hjV⟩
        all_goals
          have hv := val_eqs_of_eq hEq
          rw [hiV, hjV] at hv
          rcases hv with ⟨hb, ha⟩
          simp only [Prod.fst, Prod.snd, Fin.val_mk] at hb ha
          omega
  · have hi1 : 1 ≤ i := by omega
    by_cases hiF : i ≤ 2 * d + 2
    · have hi_form := iter43_fwd_formula M d hdM hd1 i hi1 hiF
      by_cases hjF : j ≤ 2 * d + 2
      · have hj_form := iter43_fwd_formula M d hdM hd1 j (by omega) hjF
        rcases hi_form with ⟨hi0m, hiV⟩ | ⟨hi1m, hiV⟩ <;>
        rcases hj_form with ⟨hj0m, hjV⟩ | ⟨hj1m, hjV⟩
        all_goals
          have hv := val_eqs_of_eq hEq
          rw [hiV, hjV] at hv
          rcases hv with ⟨hb, ha⟩
          simp only [Prod.fst, Prod.snd, Fin.val_mk] at hb ha
          omega
      · by_cases hjT : j = 2 * d + 3
        · have hjV := iter43_turn_formula M d hdM hd1 j hjT
          rcases hi_form with ⟨hi0m, hiV⟩ | ⟨hi1m, hiV⟩
          all_goals
            have hv := val_eqs_of_eq hEq
            rw [hiV, hjV] at hv
            rcases hv with ⟨hb, ha⟩
            simp only [Prod.fst, Prod.snd, Fin.val_mk] at hb ha
            omega
        · have hjB : 2 * d + 4 ≤ j := by omega
          have hj_form := iter43_back_formula M d hdM hd1 j hjB hj
          rcases hi_form with ⟨hi0m, hiV⟩ | ⟨hi1m, hiV⟩ <;>
          rcases hj_form with ⟨hj0m, hjV⟩ | ⟨hj1m, hjV⟩
          all_goals
            have hv := val_eqs_of_eq hEq
            rw [hiV, hjV] at hv
            rcases hv with ⟨hb, ha⟩
            simp only [Prod.fst, Prod.snd, Fin.val_mk] at hb ha
            omega
    · by_cases hiT : i = 2 * d + 3
      · have hiV := iter43_turn_formula M d hdM hd1 i hiT
        have hjB : 2 * d + 4 ≤ j := by omega
        have hj_form := iter43_back_formula M d hdM hd1 j hjB hj
        rcases hj_form with ⟨hj0m, hjV⟩ | ⟨hj1m, hjV⟩
        all_goals
          have hv := val_eqs_of_eq hEq
          rw [hiV, hjV] at hv
          rcases hv with ⟨hb, ha⟩
          simp only [Prod.fst, Prod.snd, Fin.val_mk] at hb ha
          omega
      · have hiB : 2 * d + 4 ≤ i := by omega
        have hi_form := iter43_back_formula M d hdM hd1 i hiB hi
        have hjB : 2 * d + 4 ≤ j := by omega
        have hj_form := iter43_back_formula M d hdM hd1 j hjB hj
        rcases hi_form with ⟨hi0m, hiV⟩ | ⟨hi1m, hiV⟩ <;>
        rcases hj_form with ⟨hj0m, hjV⟩ | ⟨hj1m, hjV⟩
        all_goals
          have hv := val_eqs_of_eq hEq
          rw [hiV, hjV] at hv
          rcases hv with ⟨hb, ha⟩
          simp only [Prod.fst, Prod.snd, Fin.val_mk] at hb ha
          omega

end XLadder

namespace XLadder

lemma exists_cycle43 (M d : ℕ) (hd1 : 1 ≤ d) (hdMle : d ≤ M - 1) :
    ∃ c : ZMod (4 * d + 3) → V M, Cyc M (4 * d + 3) c := by
  haveI : NeZero (4 * d + 3) := ⟨by omega⟩
  have hdM : d < M := by omega
  refine ⟨fun x => iter (next43 M d hdM) x.val (v043 M d hdM), ?_⟩
  apply cyc_of_orbit (hk := by omega) (f := next43 M d hdM) (v0 := v043 M d hdM)
  · exact iter43_period M d hdM hd1
  · exact iter43_distinct M d hdM hd1
  · intro n hn
    rw [iter_succ]
    by_cases hn0 : n = 0
    · have hV : iter (next43 M d hdM) n (v043 M d hdM) =
          (((⟨0, by omega⟩ : Fin M)), (1 : Fin 4)) := by
        have hv : v043 M d hdM = (((⟨0, by omega⟩ : Fin M)), (1 : Fin 4)) := rfl
        calc iter (next43 M d hdM) n (v043 M d hdM)
            = iter (next43 M d hdM) 0 (v043 M d hdM) :=
              congrArg (fun q => iter (next43 M d hdM) q (v043 M d hdM)) hn0
          _ = (((⟨0, by omega⟩ : Fin M)), (1 : Fin 4)) := hv
      rw [hV]
      rw [next43_p2_zero M d hdM (⟨0, by omega⟩ : Fin M) rfl]
      exact adj_pend_rev M rfl
    · by_cases hF : n ≤ 2 * d + 2
      · have hform := iter43_fwd_formula M d hdM hd1 n (by omega) hF
        rcases hform with ⟨h0, hV⟩ | ⟨h1, hV⟩
        · rw [hV]
          rw [next43_p1 M d hdM]
          exact adj_p1_q1 M _
        · rw [hV]
          by_cases hs : (n - 1) / 2 < d
          · rw [next43_q1_lt M d hdM _ hs]
            exact adj_wire1 M (i := (⟨(n - 1) / 2, by have := hdM; omega⟩ : Fin M))
              (j := (⟨(n - 1) / 2 + 1, by have := hdM; omega⟩ : Fin M))
              (by simp only [Fin.val_mk])
          · have hseq : (n - 1) / 2 = d := by omega
            rw [next43_q1_ge M d hdM _ (by omega)]
            have hblk : (⟨(n - 1) / 2, by have := hdM; omega⟩ : Fin M) = ⟨d, hdM⟩ := Fin.ext hseq
            rw [hblk]
            exact adj_q1_p2 M _
      · by_cases hT : n = 2 * d + 3
        · have hV := iter43_turn_formula M d hdM hd1 n hT
          rw [hV]
          rw [next43_p2_pos M d hdM (⟨d, hdM⟩ : Fin M) (by simp only [Fin.val_mk]; omega)]
          exact adj_p2_q2_prev M (i := ⟨d, hdM⟩)
            (j := (⟨d - 1, by have := hdM; omega⟩ : Fin M)) (by simp only [Fin.val_mk]; omega)
        · have hB : 2 * d + 4 ≤ n := by omega
          have hform := iter43_back_formula M d hdM hd1 n hB hn
          rcases hform with ⟨h0, hV⟩ | ⟨h1, hV⟩
          · rw [hV]
            rw [next43_q2 M d hdM]
            exact adj_q2_p2 M _
          · rw [hV]
            have hpos : 0 < d - 1 - (n - (2 * d + 4)) / 2 := by omega
            rw [next43_p2_pos M d hdM _ (by simp only [Fin.val_mk]; omega)]
            exact adj_p2_q2_prev M
              (i := (((⟨d - 1 - (n - (2 * d + 4)) / 2, by omega⟩ : Fin M))))
              (j := (((⟨d - 1 - (n - (2 * d + 4)) / 2 - 1, by omega⟩ : Fin M))))
              (by simp only [Fin.val_mk]; omega)

end XLadder

namespace XLadder

noncomputable def nextBig (M : ℕ) (hM : 0 < M) (u : V M) : V M :=
  if h0 : u.2.val = 0 then
    (if hz : u.1.val = 0 then (u.1, (1 : Fin 4))
     else ((⟨u.1.val - 1, by have := u.1.isLt; omega⟩ : Fin M), (2 : Fin 4)))
  else if h2 : u.2.val = 2 then (u.1, (0 : Fin 4))
  else if h1 : u.2.val = 1 then (u.1, (3 : Fin 4))
  else
    (if hl : u.1.val + 1 = M then (u.1, (2 : Fin 4))
     else ((⟨u.1.val + 1, by have := u.1.isLt; omega⟩ : Fin M), (1 : Fin 4)))

lemma nextBig_p1_zero (M : ℕ) (hM : 0 < M) (i : Fin M) (h : i.val = 0) :
    nextBig M hM (i, (0 : Fin 4)) = (i, (1 : Fin 4)) := by simp [nextBig, h]

lemma nextBig_p1_pos (M : ℕ) (hM : 0 < M) (i : Fin M) (h : i.val ≠ 0) :
    nextBig M hM (i, (0 : Fin 4)) =
      ((⟨i.val - 1, by have := i.isLt; omega⟩ : Fin M), (2 : Fin 4)) := by
  simp [nextBig, h]

lemma nextBig_p2 (M : ℕ) (hM : 0 < M) (i : Fin M) :
    nextBig M hM (i, (1 : Fin 4)) = (i, (3 : Fin 4)) := by simp [nextBig]

lemma nextBig_q1 (M : ℕ) (hM : 0 < M) (i : Fin M) :
    nextBig M hM (i, (2 : Fin 4)) = (i, (0 : Fin 4)) := by simp [nextBig]

lemma nextBig_q2_last (M : ℕ) (hM : 0 < M) (i : Fin M) (h : i.val + 1 = M) :
    nextBig M hM (i, (3 : Fin 4)) = (i, (2 : Fin 4)) := by simp [nextBig, h]

lemma nextBig_q2_pos (M : ℕ) (hM : 0 < M) (i : Fin M) (h : i.val + 1 ≠ M) :
    nextBig M hM (i, (3 : Fin 4)) =
      ((⟨i.val + 1, by have := i.isLt; omega⟩ : Fin M), (1 : Fin 4)) := by
  simp [nextBig, h]

noncomputable def v0Big (M : ℕ) (hM : 0 < M) : V M :=
  ((⟨0, hM⟩ : Fin M), (0 : Fin 4))

lemma iterBig_fwd_comb (M : ℕ) (hM : 0 < M) (s : ℕ) (hs : s ≤ M - 1) :
    iter (nextBig M hM) (2 * s + 1) (v0Big M hM) =
      (((⟨s, by omega⟩ : Fin M)), (1 : Fin 4)) ∧
    iter (nextBig M hM) (2 * s + 2) (v0Big M hM) =
      (((⟨s, by omega⟩ : Fin M)), (3 : Fin 4)) := by
  induction s with
  | zero =>
    constructor
    · have h := nextBig_p1_zero M hM (⟨0, hM⟩ : Fin M) rfl
      simpa [v0Big] using h
    · rw [show 2 * 0 + 2 = (2 * 0 + 1) + 1 by omega, iter_succ]
      have h1 : iter (nextBig M hM) (2 * 0 + 1) (v0Big M hM) =
          (((⟨0, by omega⟩ : Fin M)), (1 : Fin 4)) := by
        have h := nextBig_p1_zero M hM (⟨0, hM⟩ : Fin M) rfl
        simpa [v0Big] using h
      rw [h1, nextBig_p2]
  | succ s ih =>
    have hs' : s ≤ M - 1 := by omega
    obtain ⟨ihp, ihq⟩ := ih hs'
    have hslt : s + 1 ≤ M - 1 := by omega
    have hlast : s + 1 ≠ M := by omega
    have hprev : iter (nextBig M hM) (2 * (s + 1) + 1) (v0Big M hM) =
        (((⟨s + 1, by omega⟩ : Fin M)), (1 : Fin 4)) := by
      rw [show 2 * (s + 1) + 1 = (2 * s + 2) + 1 by omega, iter_succ, ihq]
      have hnext := nextBig_q2_pos M hM (⟨s, by omega⟩ : Fin M) (by simp only [Fin.val_mk]; omega)
      rw [hnext]
    constructor
    · exact hprev
    · rw [show 2 * (s + 1) + 2 = (2 * (s + 1) + 1) + 1 by omega, iter_succ, hprev,
        nextBig_p2]

lemma iterBig_turn1 (M : ℕ) (hM : 0 < M) :
    iter (nextBig M hM) (2 * M + 1) (v0Big M hM) =
      (((⟨M - 1, by omega⟩ : Fin M)), (2 : Fin 4)) := by
  have h := (iterBig_fwd_comb M hM (M - 1) (by omega)).2
  have hval : 2 * (M - 1) + 2 = 2 * M := by omega
  have hq : iter (nextBig M hM) (2 * M) (v0Big M hM) =
      (((⟨M - 1, by omega⟩ : Fin M)), (3 : Fin 4)) := by
    calc iter (nextBig M hM) (2 * M) (v0Big M hM)
        = iter (nextBig M hM) (2 * (M - 1) + 2) (v0Big M hM) :=
          (congrArg (fun q => iter (nextBig M hM) q (v0Big M hM)) hval).symm
      _ = (((⟨M - 1, by omega⟩ : Fin M)), (3 : Fin 4)) := h
  rw [show 2 * M + 1 = (2 * M) + 1 by omega, iter_succ, hq]
  have hlast : (⟨M - 1, by omega⟩ : Fin M).val + 1 = M := by simp only [Fin.val_mk]; omega
  rw [nextBig_q2_last M hM _ hlast]

lemma iterBig_back_comb (M : ℕ) (hM : 0 < M) (s : ℕ) (hs : s ≤ M - 1) :
    iter (nextBig M hM) (2 * M + 1 + 2 * s) (v0Big M hM) =
      (((⟨M - 1 - s, by omega⟩ : Fin M)), (2 : Fin 4)) ∧
    iter (nextBig M hM) (2 * M + 2 + 2 * s) (v0Big M hM) =
      (((⟨M - 1 - s, by omega⟩ : Fin M)), (0 : Fin 4)) := by
  induction s with
  | zero =>
    have hq := iterBig_turn1 M hM
    constructor
    · simpa using hq
    · rw [show 2 * M + 2 + 2 * 0 = (2 * M + 1) + 1 by omega, iter_succ, hq,
        nextBig_q1]
      exact Prod.ext (Fin.ext rfl) rfl
  | succ s ih =>
    have hs' : s ≤ M - 1 := by omega
    obtain ⟨ihq, ihp⟩ := ih hs'
    have hslt : s < M - 1 := by omega
    have hpos : (⟨M - 1 - s, by omega⟩ : Fin M).val ≠ 0 := by
      simp only [Fin.val_mk]; omega
    have hqnext : iter (nextBig M hM) (2 * M + 1 + 2 * (s + 1)) (v0Big M hM) =
        (((⟨M - 1 - (s + 1), by omega⟩ : Fin M)), (2 : Fin 4)) := by
      rw [show 2 * M + 1 + 2 * (s + 1) = (2 * M + 2 + 2 * s) + 1 by omega,
        iter_succ, ihp]
      have hnext := nextBig_p1_pos M hM (⟨M - 1 - s, by omega⟩ : Fin M) hpos
      rw [hnext]
      exact Prod.ext (Fin.ext (by simp only [Fin.val_mk]; omega)) rfl
    constructor
    · exact hqnext
    · rw [show 2 * M + 2 + 2 * (s + 1) = (2 * M + 1 + 2 * (s + 1)) + 1 by omega,
        iter_succ, hqnext, nextBig_q1]

lemma iterBig_period (M : ℕ) (hM : 0 < M) :
    iter (nextBig M hM) (4 * M) (v0Big M hM) = v0Big M hM := by
  have h := (iterBig_back_comb M hM (M - 1) (by omega)).2
  have hstep : 4 * M = 2 * M + 2 + 2 * (M - 1) := by omega
  calc iter (nextBig M hM) (4 * M) (v0Big M hM)
      = iter (nextBig M hM) (2 * M + 2 + 2 * (M - 1)) (v0Big M hM) :=
        congrArg (fun q => iter (nextBig M hM) q (v0Big M hM)) hstep
    _ = (((⟨M - 1 - (M - 1), by omega⟩ : Fin M)), (0 : Fin 4)) := h
    _ = v0Big M hM := Prod.ext (Fin.ext (by simp only [v0Big, Fin.val_mk]; omega)) rfl

end XLadder

namespace XLadder

lemma iterBig_fwd_formula (M : ℕ) (hM : 0 < M) (n : ℕ)
    (hn1 : 1 ≤ n) (hn2 : n ≤ 2 * M) :
    let m := n - 1
    (m % 2 = 0 ∧ iter (nextBig M hM) n (v0Big M hM) =
      (((⟨m / 2, by omega⟩ : Fin M)), (1 : Fin 4))) ∨
    (m % 2 = 1 ∧ iter (nextBig M hM) n (v0Big M hM) =
      (((⟨m / 2, by omega⟩ : Fin M)), (3 : Fin 4))) := by
  intro m
  have hdm : m = 2 * (m / 2) + m % 2 := by
    have := Nat.div_add_mod m 2
    omega
  have hmlt := Nat.mod_lt m (by decide : 0 < 2)
  have hle : m / 2 ≤ M - 1 := by omega
  have hc := iterBig_fwd_comb M hM (m / 2) hle
  by_cases h0 : m % 2 = 0
  · left
    refine ⟨h0, ?_⟩
    have heq : n = 2 * (m / 2) + 1 := by omega
    calc iter (nextBig M hM) n (v0Big M hM)
        = iter (nextBig M hM) (2 * (m / 2) + 1) (v0Big M hM) :=
          congrArg (fun q => iter (nextBig M hM) q (v0Big M hM)) heq
      _ = (((⟨m / 2, by omega⟩ : Fin M)), (1 : Fin 4)) := hc.1
  · right
    have h1 : m % 2 = 1 := by omega
    refine ⟨h1, ?_⟩
    have heq : n = 2 * (m / 2) + 2 := by omega
    calc iter (nextBig M hM) n (v0Big M hM)
        = iter (nextBig M hM) (2 * (m / 2) + 2) (v0Big M hM) :=
          congrArg (fun q => iter (nextBig M hM) q (v0Big M hM)) heq
      _ = (((⟨m / 2, by omega⟩ : Fin M)), (3 : Fin 4)) := hc.2

lemma iterBig_back_formula (M : ℕ) (hM : 0 < M) (n : ℕ)
    (hn1 : 2 * M + 1 ≤ n) (hn2 : n < 4 * M) :
    let k := n - (2 * M + 1)
    (k % 2 = 0 ∧ iter (nextBig M hM) n (v0Big M hM) =
      (((⟨M - 1 - k / 2, by omega⟩ : Fin M)), (2 : Fin 4))) ∨
    (k % 2 = 1 ∧ iter (nextBig M hM) n (v0Big M hM) =
      (((⟨M - 1 - k / 2, by omega⟩ : Fin M)), (0 : Fin 4))) := by
  intro k
  have hdm : k = 2 * (k / 2) + k % 2 := by
    have := Nat.div_add_mod k 2
    omega
  have hmlt := Nat.mod_lt k (by decide : 0 < 2)
  have hle : k / 2 ≤ M - 1 := by omega
  have hc := iterBig_back_comb M hM (k / 2) hle
  by_cases h0 : k % 2 = 0
  · left
    refine ⟨h0, ?_⟩
    have heq : n = 2 * M + 1 + 2 * (k / 2) := by omega
    calc iter (nextBig M hM) n (v0Big M hM)
        = iter (nextBig M hM) (2 * M + 1 + 2 * (k / 2)) (v0Big M hM) :=
          congrArg (fun q => iter (nextBig M hM) q (v0Big M hM)) heq
      _ = (((⟨M - 1 - k / 2, by omega⟩ : Fin M)), (2 : Fin 4)) := hc.1
  · right
    have h1 : k % 2 = 1 := by omega
    refine ⟨h1, ?_⟩
    have heq : n = 2 * M + 2 + 2 * (k / 2) := by omega
    calc iter (nextBig M hM) n (v0Big M hM)
        = iter (nextBig M hM) (2 * M + 2 + 2 * (k / 2)) (v0Big M hM) :=
          congrArg (fun q => iter (nextBig M hM) q (v0Big M hM)) heq
      _ = (((⟨M - 1 - k / 2, by omega⟩ : Fin M)), (0 : Fin 4)) := hc.2

lemma iterBig_distinct (M : ℕ) (hM : 0 < M) :
    ∀ i j : ℕ, i < 4 * M → j < 4 * M → i < j →
      iter (nextBig M hM) i (v0Big M hM) ≠
        iter (nextBig M hM) j (v0Big M hM) := by
  intro i j hi hj hij hEq
  have hmdi := Nat.div_add_mod (i - 1) 2
  have hmdj := Nat.div_add_mod (j - 1) 2
  have hmmi := Nat.mod_lt (i - 1) (by decide : 0 < 2)
  have hmmj := Nat.mod_lt (j - 1) (by decide : 0 < 2)
  have hki := Nat.div_add_mod (i - (2 * M + 1)) 2
  have hkj := Nat.div_add_mod (j - (2 * M + 1)) 2
  have hkmi := Nat.mod_lt (i - (2 * M + 1)) (by decide : 0 < 2)
  have hkmj := Nat.mod_lt (j - (2 * M + 1)) (by decide : 0 < 2)
  by_cases hi0 : i = 0
  · have hiV : iter (nextBig M hM) i (v0Big M hM) =
        (((⟨0, by omega⟩ : Fin M)), (0 : Fin 4)) := by
      have hv : v0Big M hM = (((⟨0, by omega⟩ : Fin M)), (0 : Fin 4)) := rfl
      calc iter (nextBig M hM) i (v0Big M hM)
          = iter (nextBig M hM) 0 (v0Big M hM) :=
            congrArg (fun q => iter (nextBig M hM) q (v0Big M hM)) hi0
        _ = (((⟨0, by omega⟩ : Fin M)), (0 : Fin 4)) := hv
    by_cases hjB : j ≤ 2 * M
    · have hj_form := iterBig_fwd_formula M hM j (by omega) hjB
      rcases hj_form with ⟨hj0, hjV⟩ | ⟨hj1, hjV⟩
      all_goals
        have hv := val_eqs_of_eq hEq
        rw [hiV, hjV] at hv
        rcases hv with ⟨hb, ha⟩
        simp only [Prod.fst, Prod.snd, Fin.val_mk] at hb ha
        omega
    · have hjC : 2 * M + 1 ≤ j := by omega
      have hj_form := iterBig_back_formula M hM j hjC hj
      rcases hj_form with ⟨hj0, hjV⟩ | ⟨hj1, hjV⟩
      all_goals
        have hv := val_eqs_of_eq hEq
        rw [hiV, hjV] at hv
        rcases hv with ⟨hb, ha⟩
        simp only [Prod.fst, Prod.snd, Fin.val_mk] at hb ha
        omega
  · have hi1 : 1 ≤ i := by omega
    by_cases hiB : i ≤ 2 * M
    · have hi_form := iterBig_fwd_formula M hM i hi1 hiB
      by_cases hjB : j ≤ 2 * M
      · have hj_form := iterBig_fwd_formula M hM j (by omega) hjB
        rcases hi_form with ⟨hi0m, hiV⟩ | ⟨hi1m, hiV⟩ <;>
        rcases hj_form with ⟨hj0m, hjV⟩ | ⟨hj1m, hjV⟩
        all_goals
          have hv := val_eqs_of_eq hEq
          rw [hiV, hjV] at hv
          rcases hv with ⟨hb, ha⟩
          simp only [Prod.fst, Prod.snd, Fin.val_mk] at hb ha
          omega
      · have hjC : 2 * M + 1 ≤ j := by omega
        have hj_form := iterBig_back_formula M hM j hjC hj
        rcases hi_form with ⟨hi0m, hiV⟩ | ⟨hi1m, hiV⟩ <;>
        rcases hj_form with ⟨hj0m, hjV⟩ | ⟨hj1m, hjV⟩
        all_goals
          have hv := val_eqs_of_eq hEq
          rw [hiV, hjV] at hv
          rcases hv with ⟨hb, ha⟩
          simp only [Prod.fst, Prod.snd, Fin.val_mk] at hb ha
          omega
    · have hiC : 2 * M + 1 ≤ i := by omega
      have hi_form := iterBig_back_formula M hM i hiC hi
      have hjC : 2 * M + 1 ≤ j := by omega
      have hj_form := iterBig_back_formula M hM j hjC hj
      rcases hi_form with ⟨hi0m, hiV⟩ | ⟨hi1m, hiV⟩ <;>
      rcases hj_form with ⟨hj0m, hjV⟩ | ⟨hj1m, hjV⟩
      all_goals
        have hv := val_eqs_of_eq hEq
        rw [hiV, hjV] at hv
        rcases hv with ⟨hb, ha⟩
        simp only [Prod.fst, Prod.snd, Fin.val_mk] at hb ha
        omega

end XLadder

namespace XLadder

lemma adj_p1_q1_prev (M : ℕ) {i j : Fin M} (h : i.val = j.val + 1) :
    Adj M (i, (0 : Fin 4)) (j, (2 : Fin 4)) :=
  Adj_symm M _ _ (adj_wire1_rev M (i := i) (j := j) h)

lemma exists_cycleBig (M : ℕ) (hM1 : 1 ≤ M) :
    ∃ c : ZMod (4 * M) → V M, Cyc M (4 * M) c := by
  have hM : 0 < M := by omega
  haveI : NeZero (4 * M) := ⟨by omega⟩
  refine ⟨fun x => iter (nextBig M hM) x.val (v0Big M hM), ?_⟩
  apply cyc_of_orbit (hk := by omega) (f := nextBig M hM) (v0 := v0Big M hM)
  · exact iterBig_period M hM
  · exact iterBig_distinct M hM
  · intro n hn
    rw [iter_succ]
    by_cases hn0 : n = 0
    · have hV : iter (nextBig M hM) n (v0Big M hM) =
          (((⟨0, hM⟩ : Fin M)), (0 : Fin 4)) := by
        have hv : v0Big M hM = (((⟨0, hM⟩ : Fin M)), (0 : Fin 4)) := rfl
        calc iter (nextBig M hM) n (v0Big M hM)
            = iter (nextBig M hM) 0 (v0Big M hM) :=
              congrArg (fun q => iter (nextBig M hM) q (v0Big M hM)) hn0
          _ = (((⟨0, hM⟩ : Fin M)), (0 : Fin 4)) := hv
      rw [hV]
      rw [nextBig_p1_zero M hM (⟨0, hM⟩ : Fin M) rfl]
      exact adj_pend M rfl
    · by_cases hB : n ≤ 2 * M
      · have hform := iterBig_fwd_formula M hM n (by omega) hB
        rcases hform with ⟨h0, hV⟩ | ⟨h1, hV⟩
        · rw [hV]
          rw [nextBig_p2 M hM]
          exact adj_p2_q2 M _
        · rw [hV]
          by_cases hlast : (⟨(n - 1) / 2, by omega⟩ : Fin M).val + 1 = M
          · rw [nextBig_q2_last M hM _ hlast]
            exact adj_qend_rev M hlast
          · rw [nextBig_q2_pos M hM _ hlast]
            have hdm := Nat.div_add_mod (n - 1) 2
            have hmlt := Nat.mod_lt (n - 1) (by decide : 0 < 2)
            have hltval : (n - 1) / 2 + 1 < M := by
              have hne : (n - 1) / 2 + 1 ≠ M := by
                intro h
                apply hlast
                simpa only [Fin.val_mk] using h
              omega
            exact adj_wire2 M (i := (⟨(n - 1) / 2, by omega⟩ : Fin M))
              (j := (⟨(n - 1) / 2 + 1, hltval⟩ : Fin M))
              (by simp only [Fin.val_mk])
      · have hC : 2 * M + 1 ≤ n := by omega
        have hform := iterBig_back_formula M hM n hC hn
        rcases hform with ⟨h0, hV⟩ | ⟨h1, hV⟩
        · rw [hV]
          rw [nextBig_q1 M hM]
          exact adj_q1_p1 M _
        · rw [hV]
          have hpos : 0 < M - 1 - (n - (2 * M + 1)) / 2 := by omega
          rw [nextBig_p1_pos M hM _ (by simp only [Fin.val_mk]; omega)]
          exact adj_p1_q1_prev M
            (i := (⟨M - 1 - (n - (2 * M + 1)) / 2, by omega⟩ : Fin M))
            (j := (⟨M - 1 - (n - (2 * M + 1)) / 2 - 1, by omega⟩ : Fin M))
            (by simp only [Fin.val_mk]; omega)

end XLadder

namespace XLadder


end XLadder

namespace XLadder

lemma exists_cycle3 (M : ℕ) (hM : 1 ≤ M) : ∃ c : ZMod 3 → V M, Cyc M 3 c := by
  haveI : NeZero 3 := ⟨by decide⟩
  let z : Fin M := ⟨0, by omega⟩
  let l : List (V M) := [(z, (0 : Fin 4)), (z, (1 : Fin 4)), (z, (2 : Fin 4))]
  have hlen : l.length = 3 := rfl
  have hnd : l.Nodup := by
    simp [l, z]
  have hadj : ∀ (i : ℕ) (hi : i + 1 < 3),
      (G M).Adj (l.get ⟨i, by rw [hlen]; omega⟩) (l.get ⟨i + 1, by rw [hlen]; omega⟩) := by
    intro i hi
    have hi3 : i < 3 := by omega
    interval_cases i
    · simpa [l, z, G] using adj_pend M (i := z) rfl
    · simpa [l, z, G] using adj_p2_q1 M z
    · omega
  have hlast : (G M).Adj (l.get ⟨3 - 1, by rw [hlen]; omega⟩) (l.get ⟨0, by rw [hlen]; omega⟩) := by
    simpa [l, z, G] using adj_q1_p1 M z
  refine ⟨fun x => l.get ⟨x.val, by rw [hlen]; exact ZMod.val_lt x⟩, ?_⟩
  exact cyc_of_list (hk := by decide) l hlen hnd hadj hlast

lemma exists_cycle4 (M : ℕ) (hM : 1 ≤ M) : ∃ c : ZMod 4 → V M, Cyc M 4 c := by
  haveI : NeZero 4 := ⟨by decide⟩
  let z : Fin M := ⟨0, by omega⟩
  let l : List (V M) := [(z, (0 : Fin 4)), (z, (2 : Fin 4)), (z, (1 : Fin 4)), (z, (3 : Fin 4))]
  have hlen : l.length = 4 := rfl
  have hnd : l.Nodup := by
    simp [l, z]
  have hadj : ∀ (i : ℕ) (hi : i + 1 < 4),
      (G M).Adj (l.get ⟨i, by rw [hlen]; omega⟩) (l.get ⟨i + 1, by rw [hlen]; omega⟩) := by
    intro i hi
    have hi4 : i < 4 := by omega
    interval_cases i
    · simpa [l, z, G] using adj_p1_q1 M z
    · simpa [l, z, G] using adj_q1_p2 M z
    · simpa [l, z, G] using adj_p2_q2 M z
    · omega
  have hlast : (G M).Adj (l.get ⟨4 - 1, by rw [hlen]; omega⟩) (l.get ⟨0, by rw [hlen]; omega⟩) := by
    simpa [l, z, G] using adj_q2_p1 M z
  refine ⟨fun x => l.get ⟨x.val, by rw [hlen]; exact ZMod.val_lt x⟩, ?_⟩
  exact cyc_of_list (hk := by decide) l hlen hnd hadj hlast

end XLadder

namespace XLadder

lemma exists_cycle_of_InS (M k : ℕ) (hM : 1 ≤ M) (hS : InS M k) :
    ∃ c : ZMod k → V M, Cyc M k c := by
  rcases hS with h3 | h4 | h4M | ⟨d, hd1, hdMle, hlen⟩
  · subst h3; exact exists_cycle3 M hM
  · subst h4; exact exists_cycle4 M hM
  · subst h4M; exact exists_cycleBig M hM
  · rcases hlen with h2 | h3
    · subst h2; exact exists_cycle42 M d hd1 hdMle
    · subst h3; exact exists_cycle43 M d hd1 hdMle

end XLadder


namespace XLadder

/-- (H1) Every vertex of G_M has degree 3. -/
theorem H1_cubic (M : ℕ) : ∀ u : V M, (G M).degree u = 3 :=
  cubic M

/-- (H2) Every simple cycle of G_M has length in S_M. -/
theorem H2_cycle_lengths {M k : ℕ} {c : ZMod k → V M} (hc : Cyc M k c) :
    InS M k := by
  haveI : NeZero k := ⟨by have := hc.hk; omega⟩
  exact hc.cycle_length_mem_S

/-- (H3) Every element of S_M is the length of a simple cycle in G_M. -/
theorem H3_realization (M k : ℕ) (hM : 1 ≤ M) (hS : InS M k) :
    ∃ c : ZMod k → V M, Cyc M k c :=
  exists_cycle_of_InS M k hM hS

/-- (H4) For odd M, G_M has no cycle whose length is divisible by 8. -/
theorem H4_no_mod_eight {M k : ℕ} {c : ZMod k → V M} (hc : Cyc M k c)
    (hodd : Odd M) : ¬ 8 ∣ k := by
  haveI : NeZero k := ⟨by have := hc.hk; omega⟩
  exact hc.no_mul_eight_of_odd hodd

end XLadder

#print axioms XLadder.H1_cubic
#print axioms XLadder.H2_cycle_lengths
#print axioms XLadder.H3_realization
#print axioms XLadder.H4_no_mod_eight
#print axioms XLadder.Cyc.cycle_length_mem_S
#print axioms XLadder.cubic
