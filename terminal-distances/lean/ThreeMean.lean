import Heavy
import CentersThree

/-! Exact mean at cover capacity three, for all numbers of terminals. -/
namespace Centers.Cover
open SimpleGraph Centers.Four Terminals TerminalLaw Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {C : Set V} {S : Finset V}

lemma combine (c t f k : ℕ) (D : ℝ) (size : c+t=k) (hk : 2 ≤ k)
    (ht : 0 < t) (hf : f ≤ c)
    (base : D ≤ (c:ℝ)*(c-1) + 3*c^2)
    (large : c ≤ 2*f → D ≤ (c:ℝ)*(c-1)+12*f*((c:ℝ)-f)) :
    D + 2*t*(2*(c:ℝ)+3*f) + 3*t*((t:ℝ)-1) <
      (k:ℝ)*(k-1) + 12*((k^2/4:ℕ):ℝ) := by
  have t1 : (1:ℝ) ≤ t := by exact_mod_cast ht
  have par : ((k%2:ℕ):ℝ) ≤ 1 := by exact_mod_cast (show k%2 ≤ 1 by omega)
  have th := square_div_four k
  rw [← size] at par
  rw [← size, Nat.cast_add] at th ⊢
  by_cases a : 2*f ≤ c
  · have ac : 2*(f:ℝ) ≤ c := by exact_mod_cast a
    have e : (0:ℝ) < (c:ℝ) + (t-1:ℝ) := by
      have z : (2:ℝ) ≤ (c:ℝ)+t := by exact_mod_cast (show 2 ≤ c+t by omega)
      linarith
    have tc := mul_nonneg (Nat.cast_nonneg (α:=ℝ) c) (sub_nonneg.mpr t1)
    have tt := mul_nonneg (sub_nonneg.mpr t1) (show (0:ℝ) ≤ (t:ℝ)+2 by linarith)
    linarith only [base,par,th,e,tc,tt,mul_le_mul_of_nonneg_right ac (Nat.cast_nonneg (α:=ℝ) t)]
  · have full := large (by omega)
    have d : 1 ≤ 2*(f:ℝ)-c := by
      rw [le_sub_iff_add_le]
      exact_mod_cast (show 1+c ≤ 2*f by omega)
    have fc : (f:ℝ) ≤ c := by exact_mod_cast hf
    have d2 : 1 ≤ (2*(f:ℝ)-c)^2 := by nlinarith
    linarith only [th,par,full,t1,d2,sq_nonneg ((t:ℝ)-(2*(f:ℝ)-c)),
      mul_le_mul_of_nonneg_right fc (Nat.cast_nonneg (α:=ℝ) t)]

theorem h_three (conn : G.Connected) (hc : G.IsVertexCover C)
    (cap : Capacity G C 3) (hk : 2 ≤ S.card)
    (hp : ∀ x ∈ S, x ∉ C → IsPeak G x) :
    terminalAverage G S ≤ 1 + 6*balancedFactor S.card ∧
    (¬ (↑S : Set V) ⊆ C → terminalAverage G S < 1 + 6*balancedFactor S.card) := by
  classical
  obtain ⟨x,_,y,_,hne⟩ := one_lt_card.mp hk
  let _ : Nontrivial V := ⟨⟨x,y,hne⟩⟩
  have dom : Dom G C 1 6 := on_cover conn C hc 3 cap
  by_cases hall : (↑S : Set V) ⊆ C
  · refine ⟨?_,fun h => False.elim (h hall)⟩
    simpa [balancedFactor,terminalAverage] using dom.average S hk hall
  let A := S.filter (fun x => x ∈ C)
  let B := S.filter (fun x => x ∉ C)
  have he : S = A ∪ B := by
    ext x
    simp only [A,B,mem_union,mem_filter]
    tauto
  have hd : Disjoint A B := disjoint_left.mpr
    (fun _ hx hy => (mem_filter.mp hy).2 (mem_filter.mp hx).2)
  have ha : (↑A : Set V) ⊆ C := fun _ hx => (mem_filter.mp hx).2
  have hb (x : V) (hx : x ∈ B) : x ∉ C := (mem_filter.mp hx).2
  have hB : 0 < B.card := by
    by_contra hn
    have hz : B = ∅ := card_eq_zero.mp (by omega)
    rw [hz,union_empty] at he
    exact hall (he.symm ▸ ha)
  have hsize : A.card + B.card = S.card := by rw [he,card_union_of_disjoint hd]
  have pb (x : V) (hx : x ∈ B) := hp x (mem_filter.mp hx).1 (hb x hx)
  let family := A.powerset.filter fun (T : Finset V) => G.IsClique (↑T : Set V)
  have fne : family.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩⟩
    intro x hx
    simp at hx
  obtain ⟨F,hF,mx⟩ := exists_max_image family Finset.card fne
  obtain ⟨sub,cl⟩ := mem_filter.mp hF
  have sf := mem_powerset.mp sub
  have upper (T : Finset V) (s : T ⊆ A) (c : G.IsClique (↑T : Set V)) : T.card ≤ F.card :=
    mx T (mem_filter.mpr ⟨mem_powerset.mpr s,c⟩)
  have cross : (∑ x ∈ B, ∑ y ∈ A, (G.dist x y:ℝ)) ≤
      (B.card:ℝ)*(2*(A.card:ℝ)+3*F.card) := by
    simpa only [sum_const,nsmul_eq_mul] using
      sum_le_sum (s:=B) (fun x hx => three_cross_sum conn hc cap (pb x hx) (hb x hx) A ha F.card upper)
  have out := constant_upper G B 3 (fun x hx y hy _ => by
    exact_mod_cast three_out_out conn hc cap (pb x hx) (pb y hy) (hb x hx) (hb y hy))
  rw [card_offDiag_real,sum_offDiag_eq B (fun x y => (G.dist x y:ℝ)) (by simp)] at out
  have base := dom.ordered_sum A ha
  rw [card_offDiag_real] at base
  norm_num at base
  have q : (0:ℝ) ≤ ((A.card%2:ℕ):ℝ) := Nat.cast_nonneg _
  have sim := combine A.card B.card F.card S.card (∑ x ∈ A, ∑ y ∈ A, (G.dist x y:ℝ))
    hsize hk hB (card_le_card sf) (by linarith only [base,q,square_div_four A.card]) (by
      intro m
      have := heavy dom ha sf cl m
      norm_num at this
      linarith only [this])
  have hk' : (2:ℝ) ≤ S.card := by exact_mod_cast hk
  have hpos : (0:ℝ) < (S.card:ℝ)*((S.card:ℝ)-1) :=
    mul_pos (by linarith) (by linarith)
  have hstrict : terminalAverage G S < 1 + 6*balancedFactor S.card := by
    unfold terminalAverage balancedFactor
    rw [div_lt_iff₀ hpos,add_mul,mul_assoc (6:ℝ),div_mul_cancel₀ _ hpos.ne',split_distance A B he hd]
    linarith only [cross,out,sim]
  exact ⟨hstrict.le,fun _ => hstrict⟩
theorem h_three_min (conn : G.Connected) (h : coverMin G = 3)
    (hk : 2 ≤ S.card) (hp : ∀ x ∈ S, IsPeak G x) :
    terminalAverage G S ≤ 1 + 6*balancedFactor S.card ∧
    (terminalAverage G S = 1 + 6*balancedFactor S.card →
      ∀ D : Set V, G.IsVertexCover D → (G.induce D).indepNum = 3 → (↑S : Set V) ⊆ D) := by
  have use_cover (D : Set V) (hd : G.IsVertexCover D) (he : (G.induce D).indepNum = 3) :=
    h_three conn hd (fun _ hsub hind => (card_le_induced hsub hind).trans he.le) hk
      (fun x hx _ => hp x hx)
  obtain ⟨D,hd,he⟩ := exists_min_cover G
  refine ⟨(use_cover D hd (he.trans h)).1,?_⟩
  intro eq E hE he'
  by_contra hn
  exact ((use_cover E hE he').2 hn).ne eq


#print axioms h_three
#print axioms h_three_min
end
end Centers.Cover
