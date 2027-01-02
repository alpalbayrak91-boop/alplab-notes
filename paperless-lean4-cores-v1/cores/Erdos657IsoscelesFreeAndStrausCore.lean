-- Erdos657IsoscelesFreeAndStrausCore.lean — Pure-Init (<=150 lines, 0-import, 0-decide)
namespace Erdos657IsoscelesStrausCore

def IsIsoscelesFree {α : Type} (d : α → α → Nat) (P : α → Prop) : Prop :=
  ∀ x y z, P x → P y → P z → x ≠ y → y ≠ z → x ≠ z →
    d x y ≠ d y z ∧ d y z ≠ d z x ∧ d z x ≠ d x y

def AnchorInj {α : Type} (d : α → α → Nat) (P : α → Prop) : Prop :=
  ∀ x y z, P x → P y → P z → d x y = d x z → y = z

theorem anchorInj_iff_isoscelesFree {α : Type} (d : α → α → Nat) (P : α → Prop)
    (hsym : ∀ u v, d u v = d v u) (hzero : ∀ u v, d u v = 0 ↔ u = v) :
    AnchorInj d P ↔ IsIsoscelesFree d P := by
  constructor
  · intro h x y z hx hy hz hxy hyz hxz
    refine ⟨fun e => hxz (h y x z hy hx hz ((hsym y x).trans e)),
            fun e => hxy (h z x y hz hx hy (e.symm.trans (hsym y z))),
            fun e => hyz (h x y z hx hy hz (e.symm.trans (hsym z x)))⟩
  · intro h x y z hx hy hz he
    by_cases hyz : y = z
    · exact hyz
    · by_cases hxy : x = y
      · subst hxy; exact (hzero x z).mp (he.symm.trans ((hzero x x).mpr rfl))
      · by_cases hxz : x = z
        · subst hxz; exact ((hzero x y).mp (he.trans ((hzero x x).mpr rfl))).symm
        · exfalso; exact (h x y z hx hy hz hxy hyz hxz).2.2 ((hsym z x).trans he.symm)

theorem anchor_shell_singleton {α : Type} {d : α → α → Nat} {P : α → Prop}
    (h : AnchorInj d P) {x y1 y2 : α} {r : Nat}
    (hx : P x) (hy1 : P y1) (hy2 : P y2) (hr1 : d x y1 = r) (hr2 : d x y2 = r) : y1 = y2 :=
  h x y1 y2 hx hy1 hy2 (hr1.trans hr2.symm)

def absDiff (a b : Nat) : Nat := (a - b) + (b - a)
def pt013 : Fin 3 → Nat | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 3
def pt012 : Fin 3 → Nat | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2

theorem collinear_013_isoscelesFree :
    AnchorInj (fun i j : Fin 3 => absDiff (pt013 i) (pt013 j)) (fun _ => True) := by
  intro ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ _ _ _ he
  rcases (show x = 0 ∨ x = 1 ∨ x = 2 by omega) with rfl | rfl | rfl <;>
  rcases (show y = 0 ∨ y = 1 ∨ y = 2 by omega) with rfl | rfl | rfl <;>
  rcases (show z = 0 ∨ z = 1 ∨ z = 2 by omega) with rfl | rfl | rfl <;>
  simp [pt013, absDiff] at he <;> rfl

theorem collinear_012_midpoint_knockout :
    ¬ AnchorInj (fun i j : Fin 3 => absDiff (pt012 i) (pt012 j)) (fun _ => True) := by
  intro h
  have heq : (⟨0, by omega⟩ : Fin 3) = ⟨2, by omega⟩ :=
    h ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨2, by omega⟩ trivial trivial trivial rfl
  injection heq with hv; omega

def bitAt (u j : Nat) : Nat := (u / 2 ^ j) % 2
def coord0 (j u : Nat) : Nat := 2 ^ (j / 2) * bitAt u j
def coord1 (j u : Nat) : Nat := if j % 2 = 1 then 2 ^ (j / 2) * bitAt u j else 0

def pairStepSq (j u v : Nat) : Nat :=
  absDiff (coord0 j u) (coord0 j v) * absDiff (coord0 j u) (coord0 j v) +
  absDiff (coord1 j u) (coord1 j v) * absDiff (coord1 j u) (coord1 j v)

def strausDistSq : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | j + 1, u, v => strausDistSq j u v + pairStepSq j u v

theorem two_mul_div_two_pow (j : Nat) :
    2 ^ (j / 2) * 2 ^ (j / 2) * (if j % 2 = 1 then 2 else 1) = 2 ^ j := by
  have hpow : 2 ^ (j / 2) * 2 ^ (j / 2) = 2 ^ (2 * (j / 2)) := by rw [Nat.two_mul, Nat.pow_add]
  rw [hpow]
  rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with h0 | h1
  · simp [h0]; rw [show 2 * (j / 2) = j by omega]
  · simp [h1, ← Nat.pow_succ]; rw [show 2 * (j / 2) + 1 = j by omega]

theorem pairStepSq_eval (j u v : Nat) :
    pairStepSq j u v = if bitAt u j = bitAt v j then 0 else 2 ^ j := by
  have hb1 : bitAt u j = 0 ∨ bitAt u j = 1 := by simp [bitAt]; omega
  have hb2 : bitAt v j = 0 ∨ bitAt v j = 1 := by simp [bitAt]; omega
  have hpow := two_mul_div_two_pow j
  simp only [pairStepSq, coord0, coord1, absDiff]
  rcases hb1 with hu | hu <;> rcases hb2 with hv | hv <;> simp [hu, hv]
  · rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with h0 | h1
    · simp [h0] at hpow ⊢; exact hpow
    · simp [h1] at hpow ⊢; rw [← Nat.mul_two]; exact hpow
  · rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with h0 | h1
    · simp [h0] at hpow ⊢; exact hpow
    · simp [h1] at hpow ⊢; rw [← Nat.mul_two]; exact hpow

theorem strausDistSq_self : ∀ k u, strausDistSq k u u = 0
  | 0, _ => rfl
  | j + 1, u => by simp [strausDistSq, pairStepSq_eval, strausDistSq_self j u]

theorem strausDistSq_lt : ∀ k u v, strausDistSq k u v < 2 ^ k
  | 0, _, _ => by simp [strausDistSq]
  | j + 1, u, v => by
    simp only [strausDistSq, pairStepSq_eval, Nat.pow_succ]
    have ih := strausDistSq_lt j u v
    by_cases h : bitAt u j = bitAt v j <;> simp [h] <;> omega

theorem mod_succ_pow_two_eq {u v j : Nat}
    (hlow : u % 2 ^ j = v % 2 ^ j) (hbit : bitAt u j = bitAt v j) :
    u % 2 ^ (j + 1) = v % 2 ^ (j + 1) := by
  have hsplit : ∀ w, w % 2 ^ (j + 1) = w % 2 ^ j + 2 ^ j * bitAt w j := by
    intro w; simp only [bitAt, Nat.pow_succ]
    have h1 := Nat.div_add_mod w (2 ^ j); have h2 := Nat.div_add_mod (w / 2 ^ j) 2
    have hlt : w % 2 ^ j < 2 ^ j := Nat.mod_lt w (Nat.pow_pos (by omega))
    have hdecomp : w = (2 ^ j * 2) * ((w / 2 ^ j) / 2) + (w % 2 ^ j + 2 ^ j * ((w / 2 ^ j) % 2)) := by
      calc w = 2 ^ j * (w / 2 ^ j) + w % 2 ^ j := h1.symm
        _ = 2 ^ j * (2 * ((w / 2 ^ j) / 2) + (w / 2 ^ j) % 2) + w % 2 ^ j := by rw [h2]
        _ = (2 ^ j * 2) * ((w / 2 ^ j) / 2) + (w % 2 ^ j + 2 ^ j * ((w / 2 ^ j) % 2)) := by
          simp only [Nat.mul_add]; ac_rfl
    have hrem_lt : w % 2 ^ j + 2 ^ j * ((w / 2 ^ j) % 2) < 2 ^ j * 2 := by
      rcases (show (w / 2 ^ j) % 2 = 0 ∨ (w / 2 ^ j) % 2 = 1 by omega) with hz | ho
      · rw [hz]; omega
      · rw [ho]; omega
    have hmod := congrArg (· % (2 ^ j * 2)) hdecomp
    rw [Nat.add_comm ((2 ^ j * 2) * _), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt] at hmod
    exact hmod
  rw [hsplit u, hsplit v, hlow, hbit]

theorem straus_anchorInj_mod : ∀ k x y z,
    strausDistSq k x y = strausDistSq k x z → y % 2 ^ k = z % 2 ^ k
  | 0, _, _, _, _ => by omega
  | j + 1, x, y, z, heq => by
    simp only [strausDistSq, pairStepSq_eval] at heq
    have hlt_y := strausDistSq_lt j x y; have hlt_z := strausDistSq_lt j x z
    have hbx : bitAt x j = 0 ∨ bitAt x j = 1 := by simp [bitAt]; omega
    have hby : bitAt y j = 0 ∨ bitAt y j = 1 := by simp [bitAt]; omega
    have hbz : bitAt z j = 0 ∨ bitAt z j = 1 := by simp [bitAt]; omega
    have hsame : bitAt y j = bitAt z j ∧ strausDistSq j x y = strausDistSq j x z := by
      rcases hbx with hx | hx <;> rcases hby with hy | hy <;> rcases hbz with hz | hz <;>
        simp [hx, hy, hz] at heq ⊢ <;> omega
    exact mod_succ_pow_two_eq (straus_anchorInj_mod j x y z hsame.2) hsame.1

theorem straus_variable_dim_sublinear_knockout (k : Nat) :
    AnchorInj (strausDistSq k) (fun u => u < 2 ^ k) ∧
    (∀ u v, u < 2 ^ k → v < 2 ^ k → u ≠ v →
      1 ≤ strausDistSq k u v ∧ strausDistSq k u v ≤ 2 ^ k - 1) := by
  have hinj : AnchorInj (strausDistSq k) (fun u => u < 2 ^ k) := fun x y z _ hy hz heq => by
    have hm := straus_anchorInj_mod k x y z heq
    rwa [Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hz] at hm
  refine ⟨hinj, fun u v hu hv hne => ⟨?_, ?_⟩⟩
  · by_cases h0 : strausDistSq k u v = 0
    · exfalso; exact hne (hinj u u v hu hu hv ((strausDistSq_self k u).trans h0.symm))
    · omega
  · have hlt := strausDistSq_lt k u v; omega

end Erdos657IsoscelesStrausCore
