import CentersCoverBall
import CentersFive

/-! Average distances of degree peaks, with the independence number of
a fixed vertex cover replacing the bipartite gap. The summation lemma
is the one from the earlier PeakAverage development. -/
namespace Centers.Cover
open SimpleGraph Centers.Four
set_option autoImplicit false
set_option maxHeartbeats 2300000
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] in
private theorem average3 (T : Finset α) (d : α → α → ℝ) (C : ℝ)
    (diag : ∀ i, d i i = 0) (sym : ∀ i j, d i j = d j i)
    (tri : ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, i ≠ j → i ≠ k → j ≠ k → d i j + d i k + d j k ≤ C)
    (sz : 3 ≤ T.card) :
    3*(∑ i ∈ T, ∑ j ∈ T, d i j) ≤ (T.card : ℝ)*(T.card-1:ℝ)*C := by
  let s : ℝ := T.card
  let A (i) := ∑ j ∈ T, d i j
  let D := ∑ i ∈ T, A i
  have pair (i) (hi : i ∈ T) (j) (hj : j ∈ T) :
      (s-4)*d i j + A i + A j ≤ (s-2)*C + (if i=j then 2*A i-(s-2)*C else 0) := by
    by_cases h : i=j
    · subst j; rw [diag,ite_eq_left rfl]; linarith
    have H (k) (hk : k ∈ T) : d i j+d i k+d j k ≤ C+(if i=k then 2*d i j-C else 0)+(if j=k then 2*d i j-C else 0) := by
      by_cases a : i=k
      · subst k; simp [Ne.symm h,diag,sym j i]; linarith
      by_cases b : j=k
      · subst k; simp [h,diag]; linarith
      simpa [a,b] using tri i hi j hj k hk h a b
    have hh := sum_le_sum (s:=T) fun k hk => H k hk
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq,ite_eq_left hi,ite_eq_left hj] at hh
    rw [ite_eq_right h]
    unfold s A
    linarith
  have row (i) (hi : i ∈ T) : (2*s-6)*A i + D ≤ (s-1)*(s-2)*C := by
    have hh := sum_le_sum (s:=T) (pair i hi)
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq,ite_eq_left hi,← mul_sum] at hh
    unfold D; unfold A s at hh ⊢
    linarith
  have hh := sum_le_sum (s:=T) row
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at hh
  have hs : (3:ℝ) ≤ s := by unfold s; exact_mod_cast sz
  change 3*D ≤ s*(s-1)*C
  apply le_of_mul_le_mul_left _ (show 0 < s-2 by linarith)
  change (2*s-6)*D+s*D ≤ s*((s-1)*(s-2)*C) at hh
  linarith

variable {G : SimpleGraph α} [DecidableRel G.Adj] {S : Finset α} {C : Set α} {q : ℕ}

omit [DecidableEq α] in
theorem perimeter_on_set (hc : G.IsVertexCover C) (conn : G.Connected)
    (cap : Capacity G C q) (hp : ∀ x ∈ S, IsPeak G x) : Perimeter G S q := by
  intro x hx y hy z hz
  exact local_peak_perimeter hc conn cap (hp x hx) (hp y hy) (hp z hz)

theorem local_peak_average (hc : G.IsVertexCover C) (conn : G.Connected)
    (cap : Capacity G C q) (hs : 3 ≤ S.card) (hp : ∀ x ∈ S, IsPeak G x) :
    Terminals.terminalAverage G S ≤ 2*(q:ℝ)-1 := by
  have ht := perimeter_on_set hc conn cap hp
  have tri (i : α) (hi : i ∈ S) (j : α) (hj : j ∈ S) (k : α) (hk : k ∈ S)
      (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
      (G.dist i j:ℝ) + G.dist i k + G.dist j k ≤ 6*(q:ℝ)-3 := by
    have H := Nat.cast_le (α := ℝ) |>.mpr (ht i hi j hj k hk ij ik jk)
    push_cast at H
    linarith
  have hh := average3 S (fun i j => (G.dist i j:ℝ)) _ (by simp)
    (fun i j => by rw [show G.dist i j = G.dist j i from G.dist_comm]) tri hs
  have hs' : (3:ℝ) ≤ S.card := by exact_mod_cast hs
  unfold Terminals.terminalAverage
  rw [div_le_iff₀ (mul_pos (by linarith : 0 < (S.card:ℝ)) (by linarith))]
  linarith

omit [DecidableEq α] in
theorem five_or_more_peaks (hc : G.IsVertexCover C) (conn : G.Connected)
    (cap : Capacity G C q) (hq : 2 ≤ q) (hs : 5 ≤ S.card)
    (hp : ∀ x ∈ S, IsPeak G x) :
    Terminals.terminalAverage G S ≤ 2*(q:ℝ)-1 - 2*((q:ℝ)-1)/25 :=
  improved_peak_average hq hc conn cap S hs hp (perimeter_on_set hc conn cap hp)

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
theorem cap_induced [Finite α] (G : SimpleGraph α) (C : Set α) :
    Capacity G C (G.induce C).indepNum :=
  fun _ hsub hind => card_le_induced hsub hind

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
theorem min_witness [Finite α] (G : SimpleGraph α) :
    ∃ C : Set α, G.IsVertexCover C ∧ Capacity G C (coverMin G) := by
  obtain ⟨C,hc,hmin⟩ := exists_min_cover G
  exact ⟨C,hc,fun _ hsub hind => (card_le_induced hsub hind).trans hmin.le⟩

omit [DecidableEq α] in
theorem perimeter_min (conn : G.Connected) {u v w : α}
    (pu : IsPeak G u) (pv : IsPeak G v) (pw : IsPeak G w)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) :
    G.dist u v + G.dist u w + G.dist v w + 3 ≤ 6*coverMin G := by
  obtain ⟨C,hc,cap⟩ := min_witness G
  exact local_peak_perimeter hc conn cap pu pv pw uv uw vw

theorem average_min (conn : G.Connected) (hs : 3 ≤ S.card)
    (hp : ∀ x ∈ S, IsPeak G x) :
    Terminals.terminalAverage G S ≤ 2*(coverMin G:ℝ)-1 := by
  obtain ⟨C,hc,cap⟩ := min_witness G
  exact local_peak_average hc conn cap hs hp

omit [DecidableEq α] in
theorem five_min (conn : G.Connected) (hq : 2 ≤ coverMin G) (hs : 5 ≤ S.card)
    (hp : ∀ x ∈ S, IsPeak G x) :
    Terminals.terminalAverage G S ≤
      2*(coverMin G:ℝ)-1 - 2*((coverMin G:ℝ)-1)/25 := by
  obtain ⟨C,hc,cap⟩ := min_witness G
  exact five_or_more_peaks hc conn cap hq hs hp

#print axioms local_peak_average
#print axioms five_or_more_peaks
#print axioms perimeter_min
#print axioms average_min
#print axioms five_min
end Centers.Cover
