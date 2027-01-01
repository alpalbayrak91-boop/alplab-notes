import StabilityDefs
import Mathlib.Tactic.IntervalCases

namespace Terminals.Stability
open SimpleGraph TerminalLaw Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical
universe u
variable {V : Type u}

theorem K_formula (k : ℕ) :
    K k = ((k/2:ℕ):ℝ)*((k:ℝ)-((k/2:ℕ):ℝ)) := by
  unfold K
  rw [← balanced_product, Nat.cast_mul, Nat.cast_sub (by omega)]

theorem pair_bounds {k : ℕ} (hk : 4 ≤ k) :
    0 < K k ∧ W k ≤ 2*K k ∧ 2*W k ≤ (k:ℝ)^2 := by
  have a : (4:ℝ) ≤ k := by exact_mod_cast hk
  have b : 2*((k/2:ℕ):ℝ) ≤ k := by exact_mod_cast (show 2*(k/2) ≤ k by omega)
  have c : (k:ℝ) ≤ 2*((k/2:ℕ):ℝ)+1 := by exact_mod_cast (show k ≤ 2*(k/2)+1 by omega)
  rw [K_formula]
  unfold W
  refine ⟨mul_pos (by linarith) (by linarith),?_,by nlinarith⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr c)]

theorem shore_lb {k n : ℕ} (hk : 4 ≤ k) {δ : ℝ} (hd : δ ≤ 1/12)
    (hs : ((k/2:ℕ):ℝ) - k*δ ≤ (n:ℝ)) : (k:ℝ)/3 < n := by
  have hd' := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg k : (0:ℝ) ≤ k)
  have c : (k:ℝ) ≤ 2*((k/2:ℕ):ℝ)+1 := by exact_mod_cast (show k ≤ 2*(k/2)+1 by omega)
  by_cases hu : 7 ≤ k
  · have u : (7:ℝ) ≤ k := by exact_mod_cast hu
    linarith
  interval_cases k <;> norm_num at hs hd' ⊢
  · linarith
  · have : (1:ℝ) < n := by linarith
    have hu : 1 < n := by exact_mod_cast this
    have : (2:ℝ) ≤ n := by exact_mod_cast hu
    linarith
  · have hh : (2:ℝ) < n := by linarith
    exact_mod_cast hh

theorem loss_formula (S : Finset V) (f : V → Bool) (i : Bool) :
    loss S f = K S.card - ((shore S f i).card:ℝ) * ((S.card:ℝ)-(shore S f i).card) := by
  have eq : ((S.filter (fun x => f x = true)).card:ℝ) +
      (S.filter (fun x => ¬f x = true)).card = (S.card:ℝ) := by
    exact_mod_cast card_filter_add_card_filter_not (s:=S) (fun x => f x = true)
  cases i
  · have he : shore S f false = S.filter (fun x => ¬f x = true) := by
      ext x
      simp [shore]
    rw [he, show (S.card:ℝ) - (S.filter (fun x => ¬f x = true)).card =
      ((S.filter (fun x => f x = true)).card:ℝ) by linarith]
    unfold loss
    ring
  · unfold shore loss
    rw [show (S.card:ℝ) - (S.filter (fun x => f x = true)).card =
      ((S.filter (fun x => ¬f x = true)).card:ℝ) by linarith]

theorem loss_nonneg (S : Finset V) (f : V → Bool) : 0 ≤ loss S f := by
  have hf := product_le_quarter_sq (S.filter (fun x => f x = true)).card
    (S.filter (fun x => ¬f x = true)).card
  rw [card_filter_add_card_filter_not] at hf
  unfold loss K
  apply sub_nonneg.mpr
  exact_mod_cast hf

theorem bad_expensive {S : Finset V} {δ : ℝ} (hd : 0 ≤ δ)
    {f : V → Bool} (hb : ¬Good S δ f) : ((S.card:ℝ)*δ)^2 < loss S f := by
  unfold Good at hb
  push Not at hb
  obtain ⟨i,hi⟩ := hb
  rw [loss_formula S f i,K_formula]
  have z : 0 ≤ (S.card:ℝ)*δ := mul_nonneg (Nat.cast_nonneg _) hd
  have hh : 2*((S.card/2:ℕ):ℝ) ≤ S.card := by
    exact_mod_cast (show 2*(S.card/2) ≤ S.card by omega)
  have h1 : (S.card:ℝ)*δ < ((S.card/2:ℕ):ℝ) - (shore S f i).card := by linarith
  have h2 : (S.card:ℝ)*δ < S.card - ((S.card/2:ℕ):ℝ) - (shore S f i).card := by linarith
  nlinarith [mul_self_lt_mul_self z h1,
    mul_nonneg (sub_nonneg.mpr hh) (le_trans z h1.le)]

lemma good_mem {S : Finset V} {δ : ℝ} {cuts : List (V → Bool)} {f : V → Bool} :
    f ∈ goodCuts S δ cuts ↔ f ∈ cuts ∧ Good S δ f := by
  simp [goodCuts]

theorem total_loss_nonneg (S : Finset V) (cuts : List (V → Bool)) :
    0 ≤ (cuts.map (loss S)).sum := by
  induction cuts with
  | nil => simp
  | cons f fs ih => simpa only [List.map_cons,List.sum_cons] using add_nonneg (loss_nonneg S f) ih

theorem bad_count (S : Finset V) {δ : ℝ} (hd : 0 ≤ δ) (cuts : List (V → Bool)) :
    (goodCuts S δ cuts).length = cuts.length ∨
    ((cuts.length:ℝ) - (goodCuts S δ cuts).length)*((S.card:ℝ)*δ)^2 <
    (cuts.map (loss S)).sum := by
  induction cuts with
  | nil => left; rfl
  | cons f fs ih =>
    by_cases h : Good S δ f
    · have eq : goodCuts S δ (f::fs) = f :: goodCuts S δ fs := by simp [goodCuts,h]
      rw [eq, List.length_cons,List.length_cons]
      rcases ih with H|H
      · exact .inl (by omega)
      right
      simp only [Nat.cast_add,Nat.cast_one,List.map_cons,List.sum_cons]
      linarith [loss_nonneg S f]
    · have eq : goodCuts S δ (f::fs) = goodCuts S δ fs := by simp [goodCuts,h]
      right
      rw [eq,List.length_cons,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_one]
      have h' := bad_expensive hd h
      rcases ih with H|H
      · rw [H]
        linarith [total_loss_nonneg S fs]
      · linarith

theorem count_bounds {S : Finset V} {h : ℕ} {δ D : ℝ} (hk : 4 ≤ S.card)
    (hd : 0 ≤ δ) (le : δ ≤ 1/12) (cuts : List (V → Bool)) (hl : cuts.length < h)
    (bud : ((h:ℝ)-1-cuts.length)*K S.card + 2*(cuts.map (loss S)).sum ≤ D)
    (eq : D = W S.card*h*δ^3) :
    (h:ℝ)-1-cuts.length ≤ 2*h*δ^3 ∧
    (cuts.length:ℝ)-(goodCuts S δ cuts).length ≤ h*δ/4 ∧
    (2 ≤ h → (goodCuts S δ cuts).length > 0) := by
  obtain ⟨kp,wk,ws⟩ := pair_bounds hk
  have hn : (0:ℝ) ≤ h := Nat.cast_nonneg _
  have ln : (cuts.length:ℝ)+1 ≤ h := by exact_mod_cast (show cuts.length + 1 ≤ h by omega)
  have dn := pow_nonneg hd 3
  have p := mul_nonneg hn dn
  have a : (h:ℝ)-1-cuts.length ≤ 2*h*δ^3 := by
    apply le_of_mul_le_mul_right _ kp
    linarith [total_loss_nonneg S cuts, mul_le_mul_of_nonneg_right wk p]
  have b : (cuts.length:ℝ)-(goodCuts S δ cuts).length ≤ h*δ/4 := by
    rcases bad_count S hd cuts with he|hx
    · rw [he,sub_self]; exact div_nonneg (mul_nonneg hn hd) (by norm_num)
    have nc := mul_nonneg (show (0:ℝ) ≤ h-1-cuts.length by linarith) kp.le
    have H : ((cuts.length:ℝ)-(goodCuts S δ cuts).length)*((S.card:ℝ)*δ)^2 <
        ((h:ℝ)*δ/4)*((S.card:ℝ)*δ)^2 := by
      linarith [mul_le_mul_of_nonneg_right ws p]
    exact (lt_of_mul_lt_mul_right H (sq_nonneg _)).le
  refine ⟨a,b,?_⟩
  intro hh
  have hh' : (2:ℝ) ≤ h := by exact_mod_cast hh
  have l3 := pow_le_pow_left₀ hd le 3
  have pos : (0:ℝ) < (goodCuts S δ cuts).length := by
    linarith [mul_le_mul_of_nonneg_left l3 hn,mul_le_mul_of_nonneg_left le hn]
  exact_mod_cast pos

lemma mem_shore {S : Finset V} {f : V → Bool} {i : Bool} {x : V} :
    x ∈ shore S f i ↔ x ∈ S ∧ f x = i := mem_filter

lemma bool_other {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

lemma bool_other' {a b : Bool} (h : a ≠ !b) : a = b := by
  cases a <;> cases b <;> simp_all

lemma no_three {A B C S : Finset V} (a : A ⊆ S) (b : B ⊆ S) (c : C ⊆ S)
    (ab : Disjoint A B) (ac : Disjoint A C)
    (ma : (S.card:ℝ)/3 < A.card) (mb : (S.card:ℝ)/3 < B.card)
    (mc : (S.card:ℝ)/3 < C.card) : ∃ x ∈ B, x ∈ C := by
  by_contra hn
  have bc : Disjoint B C := disjoint_left.mpr fun x hb hc => hn ⟨x,hb,hc⟩
  have h := card_le_card (union_subset (union_subset a b) c)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨ac,bc⟩),card_union_of_disjoint ab] at h
  have h' : (A.card:ℝ) + B.card + C.card ≤ S.card := by exact_mod_cast h
  linarith

/-- Each cut in the given family separates all of A from all of B. -/
def Opposite (cuts : List (V → Bool)) (A B : Finset V) : Prop :=
  ∀ f ∈ cuts, ∃ i : Bool, (∀ x ∈ A, f x = i) ∧ (∀ y ∈ B, f y = !i)

/-- Two outer shores. No choice of a root or a path in a tree is needed.
The smallest shore A cannot be split. Among the shores disjoint from A
take the smallest B. Three disjoint good shores are too large. -/
theorem outer_shores (S : Finset V) (cuts : List (V → Bool)) (δ : ℝ)
    (hk : 4 ≤ S.card) (hd : δ ≤ 1/12)
    (lam : laminar S cuts) (pos : 0 < cuts.length)
    (ok : ∀ f ∈ cuts, Good S δ f) :
    ∃ A B : Finset V, A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧
      ((S.card/2:ℕ):ℝ)-S.card*δ ≤ (A.card:ℝ) ∧
      ((S.card/2:ℕ):ℝ)-S.card*δ ≤ (B.card:ℝ) ∧ Opposite cuts A B := by
  let T := cuts.toFinset ×ˢ (univ : Finset Bool)
  have mem (f : V → Bool) (i : Bool) : (f,i) ∈ T ↔ f ∈ cuts := by simp [T]
  obtain ⟨f0,h0⟩ : ∃ f, f ∈ cuts := by
    cases cuts with
    | nil => simp at pos
    | cons f _ => exact ⟨f,by simp⟩
  let size (p : (V → Bool) × Bool) := (shore S p.1 p.2).card
  obtain ⟨⟨f,i⟩,hf,minA⟩ := exists_min_image T size ⟨(f0,true),(mem _ _).mpr h0⟩
  let A := shore S f i
  have fm := (mem _ _).mp hf
  have a : A ⊆ S := filter_subset _ _
  have la := ok f fm i
  have ma : (S.card:ℝ)/3 < A.card := shore_lb hk hd la
  have an : A.Nonempty := by
    apply card_pos.mp
    have hh := Nat.cast_nonneg (α:=ℝ) S.card
    have h' : (0:ℝ) < A.card := by linarith
    exact_mod_cast h'
  have constant (g : V → Bool) (hg : g ∈ cuts) : ∃ v, ∀ x ∈ A, g x = v := by
    obtain ⟨u,v,z⟩ := lam f fm g hg
    by_cases h : i = u
    · exact ⟨v,fun x hx => z x (a hx) ((mem_shore.mp hx).2.trans h)⟩
    have sub : shore S g (!v) ⊆ A := by
      intro x hx
      obtain ⟨xs,gx⟩ := mem_shore.mp hx
      have ux : f x ≠ u := fun eq => (by
        have hh := z x xs eq
        rw [hh] at gx
        cases v <;> simp at gx)
      exact mem_shore.mpr ⟨xs,(bool_other ux).trans (bool_other h).symm⟩
    have eq := eq_of_subset_of_card_le sub (minA (g,!v) ((mem _ _).mpr hg))
    exact ⟨!v,fun x hx => (mem_shore.mp (show x ∈ shore S g (!v) from eq.symm ▸ hx)).2⟩
  let U := T.filter (fun p => Disjoint A (shore S p.1 p.2))
  have memU (g : V → Bool) (j : Bool) : (g,j) ∈ U ↔
      g ∈ cuts ∧ Disjoint A (shore S g j) := by
    change (g,j) ∈ T.filter _ ↔ _
    rw [mem_filter,mem]
  have dj (g : V → Bool) (v : Bool) (h : ∀ x ∈ A, g x = v) :
      Disjoint A (shore S g (!v)) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have h' := (mem_shore.mp hy).2
    rw [h x hx] at h'
    cases v <;> simp at h'
  have uni : U.Nonempty := ⟨(f,!i),(memU _ _).mpr
    ⟨fm,dj f i fun _ hx => (mem_shore.mp hx).2⟩⟩
  obtain ⟨⟨g,j⟩,hg,minB⟩ := exists_min_image U size uni
  obtain ⟨gm,ab⟩ := (memU _ _).mp hg
  let B := shore S g j
  have b : B ⊆ S := filter_subset _ _
  have lb := ok g gm j
  have mb : (S.card:ℝ)/3 < B.card := shore_lb hk hd lb
  refine ⟨A,B,a,b,ab,la,lb,?_⟩
  intro r hr
  obtain ⟨v,rv⟩ := constant r hr
  refine ⟨v,rv,?_⟩
  let D := shore S r (!v)
  have d : D ⊆ S := filter_subset _ _
  have ad := dj r v rv
  have md : (S.card:ℝ)/3 < D.card := shore_lb hk hd (ok r hr (!v))
  obtain ⟨w,wb,wd⟩ := no_three a b d ab ad ma mb md
  obtain ⟨u,t,force⟩ := lam g gm r hr
  by_cases ju : j = u
  · have eq := (force w (b wb) ((mem_shore.mp wb).2.trans ju)).symm.trans (mem_shore.mp wd).2
    exact fun y hy => (force y (b hy) ((mem_shore.mp hy).2.trans ju)).trans eq
  have gu (x : V) (hx : x ∈ A) : g x = u := by
    have h : g x ≠ j := fun eq => disjoint_left.mp ab hx (mem_shore.mpr ⟨a hx,eq⟩)
    exact (bool_other h).trans (bool_other (Ne.symm ju)).symm
  obtain ⟨z,hz⟩ := an
  have tv := (force z (a hz) (gu z hz)).symm.trans (rv z hz)
  have sub : D ⊆ B := by
    intro x hx
    have neq : g x ≠ u := by
      intro e
      have h := (force x (d hx) e).trans tv
      have h' := (mem_shore.mp hx).2
      rw [h] at h'
      cases v <;> simp at h'
    exact mem_shore.mpr ⟨d hx,(bool_other neq).trans (bool_other ju).symm⟩
  have eq := eq_of_subset_of_card_le sub (minB (r,!v) ((memU _ _).mpr ⟨hr,ad⟩))
  exact fun y hy => (mem_shore.mp (show y ∈ D from eq.symm ▸ hy)).2

lemma steps_trivial {X : V → Bool} (x y : V) :
    0 ≤ sep X x y ∧ sep X x y ≤ 1 := by
  unfold sep
  split <;> norm_num

theorem steps_within {S : Finset V} {δ : ℝ}
    (cuts : List (V → Bool)) {x y : V}
    (same : ∀ f ∈ goodCuts S δ cuts, f x = f y) :
    steps cuts x y ≤ (cuts.length:ℝ) - (goodCuts S δ cuts).length := by
  induction cuts with
  | nil => simp [goodCuts,steps]
  | cons f fs ih =>
    have inc : ∀ g ∈ goodCuts S δ fs, g x = g y := by
      intro g h
      obtain ⟨m,u⟩ := good_mem.mp h
      exact same g (good_mem.mpr ⟨List.mem_cons_of_mem _ m,u⟩)
    have st : steps (f::fs) x y = sep f x y + steps fs x y := by simp [steps]
    rw [st]
    by_cases h : Good S δ f
    · have eq : goodCuts S δ (f::fs) = f :: goodCuts S δ fs := by simp [goodCuts,h]
      have z := same f (good_mem.mpr ⟨by simp,h⟩)
      simp only [eq,List.length_cons,Nat.cast_add,Nat.cast_one]
      have t : sep f x y = 0 := by simp [sep,z]
      linarith [ih inc]
    · have eq : goodCuts S δ (f::fs) = goodCuts S δ fs := by simp [goodCuts,h]
      simp only [eq,List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith [ih inc,(steps_trivial (X:=f) x y).2]

theorem steps_across {S : Finset V} {δ : ℝ}
    (cuts : List (V → Bool)) {x y : V}
    (diff : ∀ f ∈ goodCuts S δ cuts, f x ≠ f y) :
    ((goodCuts S δ cuts).length:ℝ) ≤ steps cuts x y := by
  induction cuts with
  | nil => simp [goodCuts,steps]
  | cons f fs ih =>
    have inc : ∀ g ∈ goodCuts S δ fs, g x ≠ g y := by
      intro g h
      obtain ⟨m,u⟩ := good_mem.mp h
      exact diff g (good_mem.mpr ⟨List.mem_cons_of_mem _ m,u⟩)
    have st : steps (f::fs) x y = sep f x y + steps fs x y := by simp [steps]
    rw [st]
    by_cases h : Good S δ f
    · have eq : goodCuts S δ (f::fs) = f :: goodCuts S δ fs := by simp [goodCuts,h]
      have z := diff f (good_mem.mpr ⟨by simp,h⟩)
      simp only [eq,List.length_cons,Nat.cast_add,Nat.cast_one]
      have t : sep f x y = 1 := by simp [sep,z]
      linarith [ih inc]
    · have eq : goodCuts S δ (f::fs) = goodCuts S δ fs := by simp [goodCuts,h]
      rw [eq]
      linarith [ih inc,(steps_trivial (X:=f) x y).1]

/-- The diagonal is omitted, so a constant offset of four costs exactly 8W. -/
def slack (G : SimpleGraph V) (cuts : List (V → Bool)) (p : V × V) :=
   4 + 3*steps cuts p.1 p.2 - (G.dist p.1 p.2:ℝ)

theorem steps_total (S : Finset V) (cuts : List (V → Bool)) :
    (∑ p ∈ S.offDiag, steps cuts p.1 p.2) ≤ 2*cuts.length*K S.card := by
  induction cuts with
  | nil => simp [steps]
  | cons f fs ih =>
    have st (x y : V) : steps (f::fs) x y = sep f x y + steps fs x y := by simp [steps]
    simp only [st,sum_add_distrib,List.length_cons,Nat.cast_add,Nat.cast_one]
    have h : (∑ p ∈ S.offDiag, sep f p.1 p.2) ≤ 2*K S.card := sep_offDiag_le S f
    linarith

theorem total_slack {G : SimpleGraph V} (S : Finset V) {cuts : List (V → Bool)} {h : ℕ}
    (hl : cuts.length < h) :
    (∑ p ∈ S.offDiag, slack G cuts p) ≤ 2*(W S.card + deficit G S h) := by
  have t := steps_total S cuts
  have kp : (0:ℝ) ≤ K S.card := Nat.cast_nonneg _
  have cl : (cuts.length:ℝ)+1 ≤ h := by exact_mod_cast (show cuts.length + 1 ≤ h by omega)
  have f := mul_le_mul_of_nonneg_right cl kp
  have he : (∑ i ∈ S.offDiag, (G.dist i.1 i.2:ℝ)) =
      ∑ x ∈ S, ∑ y ∈ S, (G.dist x y:ℝ) :=
    sum_offDiag_eq S (fun x y => (G.dist x y:ℝ)) (by simp)
  unfold slack deficit
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,he,card_offDiag_real]
  unfold W
  linarith

/-- Two orientations of the crossing pairs are disjoint subsets of the
ordered off-diagonal. In particular their total size exceeds 2k²/9. -/
theorem crossing_mass {A B S : Finset V} (a : A ⊆ S) (b : B ⊆ S)
    (ab : Disjoint A B) (ma : (S.card:ℝ)/3 < A.card) (mb : (S.card:ℝ)/3 < B.card) :
    (A ×ˢ B) ∪ (B ×ˢ A) ⊆ S.offDiag ∧
    2*(S.card:ℝ)^2/9 ≤ (((A ×ˢ B) ∪ (B ×ˢ A)).card:ℝ) := by
  constructor
  · intro p hp
    rcases mem_union.mp hp with hu|hu
    · obtain ⟨x,y⟩ := mem_product.mp hu
      exact mem_offDiag.mpr ⟨a x,b y,fun h => disjoint_left.mp ab x (h.symm ▸ y)⟩
    · obtain ⟨x,y⟩ := mem_product.mp hu
      exact mem_offDiag.mpr ⟨b x,a y,fun h => disjoint_left.mp ab y (h ▸ x)⟩
  · rw [card_union_of_disjoint (disjoint_product.mpr (.inl ab)),card_product,card_product,
        Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
    have kp : (0:ℝ) ≤ S.card := Nat.cast_nonneg _
    have bp : (0:ℝ) ≤ A.card := Nat.cast_nonneg _
    linarith [mul_le_mul ma.le mb.le (show (0:ℝ) ≤ S.card / 3 by linarith) bp]

/-- The argument with an absolute additive allowance of one on each pair.
There is no need to assume a separate lower distance estimate on the tree. -/
theorem common_slack_bound {G : SimpleGraph V} {A B S : Finset V}
    {cuts : List (V → Bool)} {h : ℕ} {δ c : ℝ} (hk : 4 ≤ S.card)
    (a : A ⊆ S) (b : B ⊆ S) (ab : Disjoint A B)
    (ma : (S.card:ℝ)/3 < A.card) (mb : (S.card:ℝ)/3 < B.card)
    (hl : cuts.length < h) (hd : 0 ≤ δ)
    (eq : deficit G S h = W S.card*h*δ^3)
    (upper : ∀ x ∈ S, ∀ y ∈ S, (G.dist x y:ℝ) ≤ 4 + 3*steps cuts x y)
    (lower : ∀ x ∈ A, ∀ y ∈ B, c ≤ slack G cuts (x,y)) :
    c ≤ 9/2*(1+h*δ^3) := by
  have dn := mul_nonneg (Nat.cast_nonneg h : (0:ℝ) ≤ h) (pow_nonneg hd 3)
  by_cases hn : c ≤ 0
  · linarith
  have pos : 0 < c := lt_of_not_ge hn
  obtain ⟨sub,card⟩ := crossing_mass a b ab ma mb
  let T := (A ×ˢ B) ∪ (B ×ˢ A)
  have sym (x y : V) : slack G cuts (x,y) = slack G cuts (y,x) := by
    have r : steps cuts x y = steps cuts y x := by simp only [steps,sep,eq_comm]
    simp only [slack,r,G.dist_comm (u:=x) (v:=y)]
  have sum : (2*(S.card:ℝ)^2/9)*c ≤ 2*(W S.card + deficit G S h) := by
    calc
      _ ≤ (T.card:ℝ)*c := mul_le_mul_of_nonneg_right card pos.le
      _ = ∑ _p ∈ T, c := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ p ∈ T, slack G cuts p := by
        apply sum_le_sum
        intro p hp
        rcases mem_union.mp hp with hu|hu
        · exact lower p.1 (mem_product.mp hu).1 p.2 (mem_product.mp hu).2
        · change c ≤ slack G cuts (p.1,p.2)
          rw [sym]
          exact lower p.2 (mem_product.mp hu).2 p.1 (mem_product.mp hu).1
      _ ≤ ∑ p ∈ S.offDiag, slack G cuts p := by
        refine sum_le_sum_of_subset_of_nonneg sub fun p hp _ => ?_
        exact sub_nonneg.mpr (upper _ (mem_offDiag.mp hp).1 _ (mem_offDiag.mp hp).2.1)
      _ ≤ _ := total_slack S hl
  have k4 : (4:ℝ) ≤ S.card := by exact_mod_cast hk
  have kp := pow_pos (show (0:ℝ) < S.card by linarith) 2
  have ws := (pair_bounds hk).2.2
  apply le_of_mul_le_mul_left _ kp
  rw [eq] at sum
  linarith [mul_le_mul_of_nonneg_right ws dn]

lemma cross_slack {G : SimpleGraph V} (conn : G.Connected)
    {A B : Finset V} {cuts : List (V → Bool)} {r q : ℝ}
    (wa : ∀ x ∈ A, ∀ y ∈ A, (G.dist x y:ℝ) ≤ r)
    (wb : ∀ x ∈ B, ∀ y ∈ B, (G.dist x y:ℝ) ≤ r)
    (far : ∀ x ∈ A, ∀ y ∈ B, q ≤ steps cuts x y)
    (x : V) (hx : x ∈ A) (y : V) (hy : y ∈ B) :
    ∀ u ∈ A, ∀ v ∈ B, 4+3*q-2*r-(G.dist x y:ℝ) ≤ slack G cuts (u,v) := by
  intro u hu v hv
  have tri (i j k : V) : (G.dist i k:ℝ) ≤ G.dist i j + G.dist j k := by
    exact_mod_cast conn.dist_triangle (u:=i) (v:=j) (w:=k)
  simp only [slack]
  linarith [tri u x y,tri u y v,wa u hu x hx,wb y hy v hv,far u hu v hv]

lemma constants {h δ n q d : ℝ} (hn : 0 ≤ h) (hd : 0 ≤ δ) (le : δ ≤ 1/12)
    (miss : h-1-n ≤ 2*h*δ^3)
    (bad : n-q ≤ h*δ/4)
    (cost : 4+3*q-2*(4+3*h*δ/4)-d ≤ 9/2*(1+h*δ^3)) :
    3*h-13-3*h*δ ≤ d := by
  have hsq := pow_le_pow_left₀ hd le 2
  have hcube : h*δ^3 ≤ h*δ/144 := by
    linarith [mul_le_mul_of_nonneg_left hsq (mul_nonneg hn hd)]
  linarith [mul_nonneg hn hd]

/-- The order-one endpoint needs no good edge. All distances on the
given set are at most four, so any equipartition suffices. -/
theorem one {G : SimpleGraph V} (S : Finset V) {δ : ℝ} (hd : 0 ≤ δ)
    (upper : ∀ x ∈ S, ∀ y ∈ S, (G.dist x y:ℝ) ≤ 4) :
    Groups G S 1 δ := by
  obtain ⟨A,a,ha⟩ := exists_subset_card_eq (show S.card/2 ≤ S.card by omega)
  let B := S \ A
  have b : B ⊆ S := sdiff_subset
  have hb : S.card/2 ≤ B.card := by
    unfold B
    rw [card_sdiff_of_subset a,ha]
    omega
  have hb' : ((S.card/2:ℕ):ℝ) ≤ B.card := by exact_mod_cast hb
  have q := mul_nonneg (Nat.cast_nonneg S.card : (0:ℝ) ≤ S.card) hd
  refine ⟨A,B,a,b,disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hy).2 hx),?_,?_,?_,?_,?_⟩
  · rw [ha]; linarith
  · linarith
  · intro x hx y hy
    simp only [Nat.cast_one]
    linarith [upper x (a hx) y (a hy)]
  · intro x hx y hy
    simp only [Nat.cast_one]
    linarith [upper x (b hx) y (b hy)]
  · intro x _ y _
    simp only [Nat.cast_one]
    linarith [Nat.cast_nonneg (α:=ℝ) (G.dist x y)]

/-- Cardinal and metric stability from a list of compatible terminal
cuts. The only structural inputs are length, compatibility, the total
edge-loss budget and the upper estimate on each pair. The identity
for δ is the cube-root normalization with no division by δ. -/
theorem stable {G : SimpleGraph V} {S : Finset V} {h : ℕ} {cuts : List (V → Bool)}
    (conn : G.Connected) (hk : 4 ≤ S.card) (hh : 1 ≤ h) (hl : cuts.length < h)
    (lam : laminar S cuts)
    (budget : ((h:ℝ)-1-cuts.length)*K S.card + 2*(cuts.map (loss S)).sum ≤ deficit G S h)
    (upper : ∀ x ∈ S, ∀ y ∈ S, (G.dist x y:ℝ) ≤ 4 + 3*(cuts.map (fun f => sep f x y)).sum)
    (δ : ℝ) (hd : 0 ≤ δ) (le : δ ≤ 1/12)
    (eq : deficit G S h = W S.card*h*δ^3) :
    Groups G S h δ := by
  by_cases ho : h=1
  · subst h
    have nil : cuts = [] := List.length_eq_zero_iff.mp (by omega)
    apply one S hd
    simpa [nil] using upper
  obtain ⟨miss,bad,pos⟩ := count_bounds hk hd le cuts hl budget eq
  have goodLam : laminar S (goodCuts S δ cuts) :=
    fun f hf g hg => lam f (good_mem.mp hf).1 g (good_mem.mp hg).1
  obtain ⟨A,B,a,b,ab,la,lb,opp⟩ :=
    outer_shores S (goodCuts S δ cuts) δ hk le goodLam (pos (by omega))
      (fun _ hm => (good_mem.mp hm).2)
  have short (x : V) (xs : x ∈ S) (y : V) (ys : y ∈ S)
      (same : ∀ f ∈ goodCuts S δ cuts, f x = f y) :
      (G.dist x y:ℝ) ≤ 4 + 3*h*δ/4 := by
    have us : (G.dist x y:ℝ) ≤ 4 + 3*steps cuts x y := upper x xs y ys
    linarith [steps_within cuts same]
  have wa : ∀ x ∈ A, ∀ y ∈ A, (G.dist x y:ℝ) ≤ 4 + 3*h*δ/4 := by
    intro x hx y hy
    apply short x (a hx) y (a hy)
    intro f hf
    obtain ⟨_,u,_⟩ := opp f hf
    exact (u x hx).trans (u y hy).symm
  have wb : ∀ x ∈ B, ∀ y ∈ B, (G.dist x y:ℝ) ≤ 4 + 3*h*δ/4 := by
    intro x hx y hy
    apply short x (b hx) y (b hy)
    intro f hf
    obtain ⟨_,_,u⟩ := opp f hf
    exact (u x hx).trans (u y hy).symm
  have far : ∀ x ∈ A, ∀ y ∈ B, ((goodCuts S δ cuts).length:ℝ) ≤ steps cuts x y := by
    intro x hx y hy
    apply steps_across
    intro f hf
    obtain ⟨i,u,v⟩ := opp f hf
    rw [u x hx,v y hy]
    cases i <;> simp
  refine ⟨A,B,a,b,ab,la,lb,wa,wb,?_⟩
  intro x hx y hy
  have bd := common_slack_bound hk a b ab (shore_lb hk le la) (shore_lb hk le lb)
    hl hd eq upper (cross_slack conn wa wb far x hx y hy)
  exact constants (Nat.cast_nonneg _) hd le miss bad bd

#print axioms count_bounds
#print axioms outer_shores
#print axioms common_slack_bound
#print axioms stable

end
end Terminals.Stability
