/- Erdos74CoreThreeColorCore.lean: Pure-Init (0 imports/sorry/decide) Frohman Core for Erdos #74
   Source: tadamcz/erdos74 (commit_sha:e127ee587c7c91267eecdb3569443d2b0ad64b52). -/
namespace Erdos74Core

structure SGraph (V : Type) where
  adj : V → V → Prop
  symm : ∀ u v, adj u v → adj v u
  loopless : ∀ v, ¬ adj v v

def Colorable3 {V : Type} (G : SGraph V) : Prop := ∃ f : V → Fin 3, ∀ u v, G.adj u v → f u ≠ f v

theorem bool_eq_of_ne_third (a b d : Bool) (h1 : a ≠ d) (h2 : b ≠ d) : a = b := by
  cases a <;> cases b <;> cases d <;> first | rfl | (exfalso; exact h1 rfl) | (exfalso; exact h2 rfl)

def avoidTwoVal : Nat → Nat → Nat | 0, 1 => 2 | 0, _ => 1 | 1, 0 => 2 | 1, _ => 0 | _, 0 => 1 | _, _ => 0

theorem avoidTwoVal_spec : ∀ (a b : Nat), a < 3 → b < 3 →
    avoidTwoVal a b < 3 ∧ avoidTwoVal a b ≠ a ∧ avoidTwoVal a b ≠ b
  | 0, 0, _, _ => by simp [avoidTwoVal]
  | 0, 1, _, _ => by simp [avoidTwoVal]
  | 0, 2, _, _ => by simp [avoidTwoVal]
  | 1, 0, _, _ => by simp [avoidTwoVal]
  | 1, 1, _, _ => by simp [avoidTwoVal]
  | 1, 2, _, _ => by simp [avoidTwoVal]
  | 2, 0, _, _ => by simp [avoidTwoVal]
  | 2, 1, _, _ => by simp [avoidTwoVal]
  | 2, 2, _, _ => by simp [avoidTwoVal]
  | _ + 3, _, ha, _ => absurd ha (by omega)
  | _, _ + 3, _, hb => absurd hb (by omega)

def avoidTwo (a b : Fin 3) : Fin 3 := ⟨avoidTwoVal a.1 b.1, (avoidTwoVal_spec a.1 b.1 a.2 b.2).1⟩

theorem avoidTwo_spec (a b : Fin 3) : avoidTwo a b ≠ a ∧ avoidTwo a b ≠ b :=
  ⟨fun h => (avoidTwoVal_spec a.1 b.1 a.2 b.2).2.1 (congrArg Fin.val h),
   fun h => (avoidTwoVal_spec a.1 b.1 a.2 b.2).2.2 (congrArg Fin.val h)⟩

def otherColor (x : Fin 3) : Fin 3 := if x.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩

theorem otherColor_ne (x : Fin 3) : otherColor x ≠ x := by
  rcases x with ⟨xv, hx⟩; unfold otherColor
  by_cases h0 : xv = 0 <;> (simp only [h0, ↓reduceIte]; intro h; injection h; omega)

def layerClosureAdj {V : Type} (G : SGraph V) (h : V → Nat) (t : Nat) (lbl : V → Bool) :
    Sum V Bool → Sum V Bool → Prop
  | Sum.inl u, Sum.inl v => h u ≤ t ∧ h v ≤ t ∧ G.adj u v
  | Sum.inl u, Sum.inr b => h u = t ∧ ∃ w, h w = t + 1 ∧ lbl w = b ∧ G.adj u w
  | Sum.inr b, Sum.inl u => h u = t ∧ ∃ w, h w = t + 1 ∧ lbl w = b ∧ G.adj u w
  | Sum.inr _, Sum.inr _ => False

def layerClosure {V : Type} (G : SGraph V) (h : V → Nat) (t : Nat) (lbl : V → Bool) : SGraph (Sum V Bool) where
  adj := layerClosureAdj G h t lbl
  symm := by intro x y hxy; cases x <;> cases y; exact ⟨hxy.2.1, hxy.1, G.symm _ _ hxy.2.2⟩; exact hxy; exact hxy; exact hxy
  loopless := by intro x hx; cases x; exact G.loopless _ hx.2.2; exact hx

theorem colorable3_of_layerClosure {V : Type} (G : SGraph V) (h : V → Nat) (t : Nat)
    (lbl c : V → Bool) (c_t2 : Bool) (hLip : ∀ u v, G.adj u v → h u ≤ h v + 1 ∧ h v ≤ h u + 1)
    (hBip : ∀ u v, G.adj u v → t + 1 ≤ h u → t + 1 ≤ h v → c u ≠ c v)
    (hL1 : ∀ x, h x = t + 1 → c x ≠ c_t2) (hL2 : ∀ x, h x = t + 2 → c x = c_t2)
    (hJ : Colorable3 (layerClosure G h t lbl)) : Colorable3 G := by
  rcases hJ with ⟨fJ, hfJ⟩
  have hB := avoidTwo_spec (fJ (Sum.inr false)) (fJ (Sum.inr true))
  let B := avoidTwo (fJ (Sum.inr false)) (fJ (Sum.inr true))
  let C := otherColor B
  have hBC : B ≠ C := fun hEq => otherColor_ne B hEq.symm
  refine ⟨fun x => if h x ≤ t then fJ (Sum.inl x) else if h x = t + 1 then fJ (Sum.inr (lbl x)) else if c x = c_t2 then B else C, ?_⟩
  intro u v huv; have hlip := hLip u v huv
  by_cases hu0 : h u ≤ t <;> by_cases hv0 : h v ≤ t
  · simp only [hu0, hv0, ↓reduceIte]; exact hfJ (Sum.inl u) (Sum.inl v) ⟨hu0, hv0, huv⟩
  · simp only [hu0, hv0, ↓reduceIte]; by_cases hv1 : h v = t + 1
    · simp only [hv1, ↓reduceIte]; exact hfJ (Sum.inl u) (Sum.inr (lbl v)) ⟨by omega, v, hv1, rfl, huv⟩
    · omega
  · simp only [hu0, hv0, ↓reduceIte]; by_cases hu1 : h u = t + 1
    · simp only [hu1, ↓reduceIte]; exact hfJ (Sum.inr (lbl u)) (Sum.inl v) ⟨by omega, u, hu1, rfl, G.symm u v huv⟩
    · omega
  · simp only [hu0, hv0, ↓reduceIte]; by_cases hu1 : h u = t + 1 <;> by_cases hv1 : h v = t + 1
    · exfalso; exact hBip u v huv (by omega) (by omega) (bool_eq_of_ne_third (c u) (c v) c_t2 (hL1 u hu1) (hL1 v hv1))
    · have hv2 : h v = t + 2 := by omega
      simp only [hu1, hv1, hL2 v hv2, ↓reduceIte]; cases lbl u; exact fun hEq => hB.1 hEq.symm; exact fun hEq => hB.2 hEq.symm
    · have hu2 : h u = t + 2 := by omega
      simp only [hu1, hL2 u hu2, hv1, ↓reduceIte]; cases lbl v; exact hB.1; exact hB.2
    · simp only [hu1, hv1, ↓reduceIte]; have hcne : c u ≠ c v := hBip u v huv (by omega) (by omega)
      by_cases hcu : c u = c_t2 <;> by_cases hcv : c v = c_t2
      · exfalso; exact hcne (hcu.trans hcv.symm)
      · simp only [hcu, hcv, ↓reduceIte]; exact hBC
      · simp only [hcu, hcv, ↓reduceIte]; exact fun hEq => hBC hEq.symm
      · exfalso; exact hcne (bool_eq_of_ne_third (c u) (c v) c_t2 hcu hcv)

theorem exists_adjacent_plateau : ∀ (D : Nat) (m : Nat → Nat),
    (∀ j ≤ D, m j ≤ m (j + 1)) → m (D + 1) ≤ D → ∃ j ≤ D, m j = m (j + 1)
  | 0, m, hmono, _ => ⟨0, Nat.le_refl 0, by have := hmono 0 (Nat.le_refl 0); omega⟩
  | D + 1, m, hmono, _ => by
      by_cases hlast : m (D + 1) = m ((D + 1) + 1)
      · exact ⟨D + 1, Nat.le_refl (D + 1), hlast⟩
      · have htop := hmono (D + 1) (Nat.le_refl (D + 1))
        rcases exists_adjacent_plateau D m (fun j hj => hmono j (by omega)) (by omega) with ⟨j, hj, heq⟩
        exact ⟨j, by omega, heq⟩

def apexSplicedCut {V : Type} (h : V → Nat) (mStar : Nat) (d c' : V → Bool) : Sum V Bool → Bool
  | Sum.inl x => if h x < mStar then d x else c' x | Sum.inr b => b

theorem apexSplicedCut_bad_implies_inner_bad {V : Type} (G : SGraph V) (h : V → Nat)
    (a mStar t : Nat) (d c' : V → Bool) (U : V → Prop) (hOrd : a < mStar ∧ mStar ≤ t)
    (hLip : ∀ u v, G.adj u v → h u ≤ h v + 1 ∧ h v ≤ h u + 1) (hMiss : ∀ x, U x → h x ≠ mStar)
    (hPlat : ∀ u v, G.adj u v → a < h u → h u ≤ t + 1 → a < h v → h v ≤ t + 1 → c' u ≠ c' v)
    (x y : Sum V Bool) (hUx : match x with | Sum.inl u => U u | Sum.inr _ => True)
    (hUy : match y with | Sum.inl v => U v | Sum.inr _ => True)
    (hadj : (layerClosure G h t c').adj x y) (hbad : apexSplicedCut h mStar d c' x = apexSplicedCut h mStar d c' y) :
    ∃ u v, x = Sum.inl u ∧ y = Sum.inl v ∧ h u < mStar ∧ h v < mStar ∧ G.adj u v ∧ d u = d v := by
  cases x with
  | inl u =>
    cases y with
    | inl v =>
      have hut := hadj.1; have hvt := hadj.2.1; have hnu := hMiss u hUx; have hnv := hMiss v hUy
      have hlip := hLip u v hadj.2.2; dsimp [apexSplicedCut] at hbad
      by_cases hu : h u < mStar <;> by_cases hv : h v < mStar
      · simp only [hu, hv, ↓reduceIte] at hbad; exact ⟨u, v, rfl, rfl, hu, hv, hadj.2.2, hbad⟩
      · omega
      · omega
      · simp only [hu, hv, ↓reduceIte] at hbad; exfalso; exact hPlat u v hadj.2.2 (by omega) (by omega) (by omega) (by omega) hbad
    | inr b =>
      rcases hadj with ⟨hut, w, hw, hcw, huw⟩; have hnu := hMiss u hUx; have hnotlt : ¬ h u < mStar := by omega
      dsimp [apexSplicedCut] at hbad; simp only [hnotlt, ↓reduceIte] at hbad
      exfalso; exact hPlat u w huw (by omega) (by omega) (by omega) (by omega) (hbad.trans hcw.symm)
  | inr b =>
    cases y with
    | inl v =>
      rcases hadj with ⟨hvt, w, hw, hcw, hvw⟩; have hnv := hMiss v hUy; have hnotlt : ¬ h v < mStar := by omega
      dsimp [apexSplicedCut] at hbad; simp only [hnotlt, ↓reduceIte] at hbad
      exfalso; exact hPlat v w hvw (by omega) (by omega) (by omega) (by omega) (hbad.symm.trans hcw.symm)
    | inr _ => exfalso; exact hadj

theorem odd_periodic_monochromatic : ∀ (k : Nat) (f : Nat → Bool),
    f (2 * k + 1) = f 0 → ∃ i < 2 * k + 1, f i = f (i + 1)
  | 0, f, h => ⟨0, by omega, h.symm⟩
  | k + 1, f, h => by
      by_cases h1 : f (2 * k + 1) = f (2 * k + 2)
      · exact ⟨2 * k + 1, by omega, h1⟩
      · by_cases h2 : f (2 * k + 2) = f (2 * k + 3)
        · exact ⟨2 * k + 2, by omega, h2⟩
        · have hcollapse := (bool_eq_of_ne_third _ _ _ h1 (fun heq => h2 heq.symm)).trans h
          rcases odd_periodic_monochromatic k f hcollapse with ⟨i, hi, heq⟩; exact ⟨i, by omega, heq⟩

theorem no_bool_buffer_for_distinct_apexes (a b : Bool) (hab : a ≠ b) : ¬ ∃ x : Bool, x ≠ a ∧ x ≠ b :=
  fun ⟨x, hxa, hxb⟩ => hab (bool_eq_of_ne_third a b x (fun h => hxa h.symm) (fun h => hxb h.symm))

end Erdos74Core
