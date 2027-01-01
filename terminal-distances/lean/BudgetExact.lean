import BudgetSupport

/-! Consequences of exact equality for the mean distance: every positive
    cut in the law is balanced, and the weighted distance profile of
    each terminal lies between the two balanced row sums. -/
namespace Terminals.STBudget
open Finset SimpleGraph TerminalLaw Centers Stability
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open scoped Classical
universe u
variable {V : Type u}

/-- Every maximizing complete-demand cut has the two balanced cardinalities
    in one of the two orders. -/
theorem balanced_sides (S : Finset V) (f : V → Bool)
    (ht : cutscore S f = 2*K S.card) :
    let a := (S.filter fun x => f x = true).card
    let b := (S.filter fun x => ¬f x = true).card
    (a = S.card/2 ∧ b = S.card - S.card/2) ∨
    (b = S.card/2 ∧ a = S.card - S.card/2) := by
  let a := (S.filter fun x => f x = true).card
  let b := (S.filter fun x => ¬f x = true).card
  have ab : a+b = S.card := card_filter_add_card_filter_not _
  have ab' : (a:ℝ)+b = S.card := by exact_mod_cast ab
  have hu := score_eq S f
  change cutscore S f + 2*(K S.card - (a:ℝ)*b) = 2*K S.card at hu
  have hK : K S.card = ((S.card/2:ℕ):ℝ)*((S.card:ℝ)-((S.card/2:ℕ):ℝ)) := by
    unfold K
    rw [← balanced_product, Nat.cast_mul, Nat.cast_sub (by omega)]
  have he : ((a:ℝ)-((S.card/2:ℕ):ℝ))*((b:ℝ)-((S.card/2:ℕ):ℝ))=0 := by
    rw [← ab'] at hK
    linarith only [hu,ht,hK]
  dsimp only
  rcases mul_eq_zero.mp he with ha|hb
  · have eq : a=S.card/2 := by exact_mod_cast (sub_eq_zero.mp ha)
    exact Or.inl ⟨eq,show b=S.card-S.card/2 by omega⟩
  · have eq : b=S.card/2 := by exact_mod_cast (sub_eq_zero.mp hb)
    exact Or.inr ⟨eq,show a=S.card-S.card/2 by omega⟩

theorem maximal_row (S : Finset V) (f : V → Bool)
    (ht : cutscore S f = 2*K S.card) (x : V) :
    (∑ y ∈ S, sep f x y)=((S.card/2:ℕ):ℝ) ∨
      (∑ y ∈ S, sep f x y)=((S.card-S.card/2:ℕ):ℝ) := by
  have sides := balanced_sides S f ht
  dsimp only at sides
  by_cases hx : f x = true
  · have e : (∑ y ∈ S, sep f x y)=((S.filter fun y => ¬f y = true).card:ℝ) := by
      rw [← sum_boole]
      apply sum_congr rfl
      intro y _
      cases h : f y <;> simp [sep,hx,h]
    rcases sides with ⟨_,eq⟩|⟨eq,_⟩
    · exact .inr (by rw [e,eq])
    · exact .inl (by rw [e,eq])
  · have e : (∑ y ∈ S, sep f x y)=((S.filter fun y => f y = true).card:ℝ) := by
      rw [← sum_boole]
      apply sum_congr rfl
      intro y _
      cases h : f y <;> simp [sep,Bool.eq_false_iff.mpr hx,h]
    rcases sides with ⟨eq,_⟩|⟨_,eq⟩
    · exact .inl (by rw [e,eq])
    · exact .inr (by rw [e,eq])

theorem coverMin_pos [Finite V] [Nontrivial V] {G : SimpleGraph V} (conn : G.Connected) :
    1 ≤ coverMin G := by
  obtain ⟨C,hc,e⟩ := exists_min_cover G
  obtain ⟨f,hf,_⟩ := retract conn hc
  obtain ⟨x,_,_⟩ := exists_pair_ne V
  have E := eligible_singleton (G:=G) (hf x)
  rw [← e]
  simpa only [Finset.card_singleton] using card_le_induced E.2.1 E.2.2.1

/-- Equality in the scalar theorem forces equality on every pair and
    maximality of every cut of positive effective mass. -/
theorem offdiag_eq [Finite V] [Nontrivial V] {G : SimpleGraph V} (conn : G.Connected)
    (S : Finset V) (eq : deficit G S (coverMin G)=0) :
    ∃ P : Mix V, P.mass = 1 ∧
       (∀ x ∈ S, ∀ y ∈ S, x ≠ y →
          (G.dist x y : ℝ) = 3 + 3*((coverMin G:ℝ)-1)*P.val x y) ∧
       (∀ j : P.Ω, 0 < 3*((coverMin G:ℝ)-1)*P.w j → cutscore S (P.bit j) = 2*K S.card) := by
  have base : 1 ≤ coverMin G := by exact coverMin_pos conn
  obtain ⟨P,hm,hd⟩ := random_cut conn
  simp only [Nat.cast_sub base,Nat.cast_one] at hd
  let c := 3*((coverMin G:ℝ)-1)
  have hc : 0 ≤ c := by
    have h : (1:ℝ) ≤ coverMin G := by exact_mod_cast base
    unfold c
    linarith
  have bound (f : V → Bool) : (∑ i ∈ S.offDiag, (1:ℝ)*sep f i.1 i.2) ≤ 2*K S.card := by
    simpa only [one_mul,K] using sep_offDiag_le S f
  have total : (∑ i ∈ S.offDiag, (1:ℝ)*(G.dist i.1 i.2:ℝ)) =
      3 * (∑ _i ∈ S.offDiag, (1:ℝ)) + c*(2*K S.card) := by
    have z := deficit_eq G S (coverMin G)
    rw [eq] at z
    simp only [one_mul, sum_const, nsmul_eq_mul, mul_one]
    unfold c
    unfold dist at z
    linarith only [z]
  obtain ⟨pairs,cuts⟩ := (mix_eq_iff S.offDiag Prod.fst Prod.snd (fun _ => 1)
    (fun i => (G.dist i.1 i.2:ℝ)) P 3 c (2*K S.card) (fun _ _ => zero_le_one) hm hc
    bound (fun i _ => hd i.1 i.2)).mp total
  refine ⟨P,hm,?_,?_⟩
  · exact fun x hx y hy hxy => pairs (x,y) (mem_offDiag.mpr ⟨hx,hy,hxy⟩) zero_lt_one
  · intro j hj
    simpa only [one_mul,cutscore] using cuts j hj

/-- Unweighted equality controls every terminal row, including odd orders. -/
theorem row_bounds [Finite V] [Nontrivial V] {G : SimpleGraph V} (conn : G.Connected)
    (S : Finset V) (eq : deficit G S (coverMin G)=0) (x : V) (hx : x ∈ S) :
    let b := 3*((coverMin G:ℝ)-1)
    let t := 3*((S.card:ℝ)-1)
    let R := ∑ y ∈ S, (G.dist x y : ℝ)
    t+b*((S.card/2:ℕ):ℝ) ≤ R ∧ R ≤ t+b*((S.card-S.card/2:ℕ):ℝ) := by
  obtain ⟨P,hm,hu,hl⟩ := offdiag_eq conn S eq
  let b := 3*((coverMin G:ℝ)-1)
  have hp : (1:ℝ) ≤ coverMin G := by exact_mod_cast coverMin_pos conn
  have hb : 0 ≤ b := by unfold b; linarith
  let a := ((S.card/2:ℕ):ℝ)
  let c := ((S.card-S.card/2:ℕ):ℝ)
  have ac : a ≤ c := by
    unfold a c
    exact_mod_cast (show S.card/2 ≤ S.card-S.card/2 by omega)
  let row (j : P.Ω) := ∑ y ∈ S, sep (P.bit j) x y
  have bounds (j : P.Ω) :
      b * P.w j * a ≤ b * P.w j * row j ∧ b * P.w j * row j ≤ b * P.w j * c := by
    rcases (mul_nonneg hb (P.pos j)).eq_or_lt with he|hlt
    · simp [← he]
    rcases maximal_row S _ (hl j hlt) x with h|h
    · have ha : row j = a := h
      rw [ha]
      exact ⟨le_rfl, mul_le_mul_of_nonneg_left ac hlt.le⟩
    · have hf : row j = c := h
      rw [hf]
      exact ⟨mul_le_mul_of_nonneg_left ac hlt.le, le_rfl⟩
  have lower : (∑ j, b * P.w j * a) ≤ ∑ j, b * P.w j * row j :=
    sum_le_sum (fun j _ => (bounds j).1)
  have upper : (∑ j, b * P.w j * row j) ≤ ∑ j, b * P.w j * c :=
    sum_le_sum (fun j _ => (bounds j).2)
  have pt : ∑ j, P.w j = 1 := hm
  rw [← sum_mul,← mul_sum,pt,mul_one] at lower
  rw [← sum_mul,← mul_sum,pt,mul_one] at upper
  have same : (∑ y ∈ S, (G.dist x y : ℝ)) =
      3 * ((S.card:ℝ)-1) + ∑ j, b*P.w j*row j := by
    have H (y : V) (hy : y ∈ S) :
        (G.dist x y:ℝ) = (3-(if y=x then 3 else 0)) +
          ∑ j, b*P.w j*sep (P.bit j) x y := by
      by_cases e : y=x
      · subst y
        simp [sep]
      · rw [ite_eq_right e,sub_zero,hu x hx y hy (Ne.symm e)]
        simp only [Mix.val, b, mul_assoc, mul_sum]
    rw [sum_congr rfl H,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
        sum_ite_eq' S x (fun _ => (3:ℝ)),ite_eq_left hx,sum_comm (s:=S)]
    unfold row
    simp only [mul_sum]
    ring
  dsimp only
  rw [same]
  exact ⟨add_le_add le_rfl lower,add_le_add le_rfl upper⟩

theorem row_even [Finite V] [Nontrivial V] {G : SimpleGraph V} (conn : G.Connected)
    (S : Finset V) (eq : deficit G S (coverMin G)=0) {m : ℕ} (size : S.card=2*m)
    (x : V) (hx : x ∈ S) :
    (∑ y ∈ S, (G.dist x y : ℝ)) =
      3*((S.card:ℝ)-1)+3*((coverMin G:ℝ)-1)*(m:ℝ) := by
  have h := row_bounds conn S eq x hx
  dsimp only at h
  rw [show S.card/2=m by omega, show S.card-m=m by omega] at h
  exact le_antisymm h.2 h.1

#print axioms row_even
#print axioms row_bounds
#print axioms coverMin_pos
#print axioms balanced_sides
#print axioms maximal_row
#print axioms offdiag_eq
end
end Terminals.STBudget
