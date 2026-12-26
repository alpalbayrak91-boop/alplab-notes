/-
  KolL/KalibrasyonK4.lean — Non-vacuity and positive/negative cycle-detection calibration
  for `Cizge`, `Basit`, `Kubik`, `IkiBaglantili`, and `BasitCevrim` on the complete graph K_4.
  Pure-Init Lean 4 (no Mathlib).
-/
import KolL.SomutIfade

namespace KolL

def k4 : Cizge := kenarListesinden 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

private theorem decide_iff_eq_k4 {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    decide P = decide Q := by
  by_cases hp : P
  · have hq : Q := h.mp hp
    simp [hp, hq]
  · have hq : ¬ Q := fun hq => hp (h.mpr hq)
    simp [hp, hq]

theorem k4_basit : Basit k4 := by
  refine ⟨?_, ?_, ?_⟩
  · intro u
    simp [k4, kenarListesinden]
  · intro u v
    simp only [k4, kenarListesinden]
    apply decide_iff_eq_k4
    constructor
    · rintro ⟨hu, hv, hne, hm⟩
      exact ⟨hv, hu, Ne.symm hne, hm.symm⟩
    · rintro ⟨hv, hu, hne, hm⟩
      exact ⟨hu, hv, Ne.symm hne, hm.symm⟩
  · intro u v h
    simp only [k4, kenarListesinden, decide_eq_true_eq] at h
    exact ⟨h.1, h.2.1⟩

theorem k4_kubik : Kubik k4 := by
  intro u hu
  have hu4 : u < 4 := hu
  have : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

private theorem k4_adj_farkli (a b : Nat) (ha : a < 4) (hb : b < 4) (hab : a ≠ b) :
    k4.adj a b = true := by
  have ha4 : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have hb4 : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases ha4 with rfl | rfl | rfl | rfl <;> rcases hb4 with rfl | rfl | rfl | rfl
  all_goals first | exact absurd rfl hab | decide

theorem k4_ikiBaglantili : IkiBaglantili k4 := by
  refine ⟨by decide, ?_⟩
  intro z a b ha hb haz hbz
  have ha4 : a < 4 := ha
  have hb4 : b < 4 := hb
  by_cases hab : a = b
  · subst hab
    refine ⟨[a], ?_, ?_⟩
    · refine ⟨by simp, rfl, rfl, by simp, ?_, trivial⟩
      intro u hu; simp at hu; subst hu; exact ha
    · simp; exact Ne.symm haz
  · refine ⟨[a, b], ?_, ?_⟩
    · refine ⟨by simp, rfl, rfl, by simp [hab], ?_, ⟨k4_adj_farkli a b ha4 hb4 hab, trivial⟩⟩
      intro u hu; simp at hu; rcases hu with rfl | rfl <;> assumption
    · intro hz; simp at hz; rcases hz with rfl | rfl
      · exact haz rfl
      · exact hbz rfl

theorem k4_cevrim3_var : ∃ vs : List Nat, BasitCevrim k4 vs ∧ vs.length = 3 := by
  refine ⟨[0, 1, 2], ?_, rfl⟩
  refine ⟨0, 1, 2, [], rfl, by decide, ?_, ⟨by decide, by decide, trivial⟩, by decide⟩
  intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> decide

theorem k4_cevrim4_var : ∃ vs : List Nat, BasitCevrim k4 vs ∧ vs.length = 4 := by
  refine ⟨[0, 1, 2, 3], ?_, rfl⟩
  refine ⟨0, 1, 2, [3], rfl, by decide, ?_, ⟨by decide, by decide, by decide, trivial⟩, by decide⟩
  intro z hz; simp at hz; rcases hz with rfl | rfl | rfl | rfl <;> decide

theorem k4_cevrim5_yok : ¬ ∃ vs : List Nat, BasitCevrim k4 vs ∧ vs.length = 5 := by
  rintro ⟨vs, ⟨u, v, w, rest, hvs, hnd, hlt, _, _⟩, hlen⟩
  subst hvs
  match rest, hlen with
  | [x, y], _ =>
    have hu : u < 4 := hlt u (by simp)
    have hv : v < 4 := hlt v (by simp)
    have hw : w < 4 := hlt w (by simp)
    have hx : x < 4 := hlt x (by simp)
    have hy : y < 4 := hlt y (by simp)
    simp [List.Nodup] at hnd
    omega

end KolL
