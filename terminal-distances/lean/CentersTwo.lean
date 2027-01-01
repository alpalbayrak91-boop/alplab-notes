import CentersCoverBase
import CentersAverage

/-! Capacity two. Peaks outside the cover lie within two steps of the
cover. Among those peaks the distance-three graph is triangle-free. -/

namespace Centers.Cover
open SimpleGraph Finset Centers.Four

variable {V : Type*} {G : SimpleGraph V} {u v : V} {C : Set V} {T : Finset V}

def threeGraph (G : SimpleGraph V) : SimpleGraph V where
  Adj x y := G.dist x y = 3
  symm := by
    constructor
    intro x y h
    rw [G.dist_comm]
    exact h
  loopless := by
    constructor
    intro x
    simp

noncomputable def farBit (G : SimpleGraph V) (x y : V) : ℝ :=
  if G.dist x y = 3 then 1 else 0

/-- Mantel's inequality in ordered-pair form. Choose a vertex of maximum
degree. Its neighborhood is an independent set A, hence all edges have
at least one endpoint in the complement B. -/
theorem far_count (T : Finset V)
    (ht : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, G.dist x y = 3 → G.dist x z = 3 →
      G.dist y z = 3 → False) :
    (∑ x ∈ T, ∑ y ∈ T, farBit G x y) ≤ 2*((T.card^2/4 : ℕ) : ℝ) := by
  classical
  by_cases hn : T.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hn]
    simp
  let N (x : V) := T.filter (fun y => G.dist x y = 3)
  obtain ⟨u,hu,hmax⟩ := T.exists_max_image (fun x => (N x).card) hn
  let A := N u
  let B := T.filter (fun y => ¬G.dist u y = 3)
  have ha (x : V) (hx : x ∈ A) : x ∈ T ∧ G.dist u x = 3 := mem_filter.mp hx
  have hb (x : V) (hx : x ∈ B) : x ∈ T := (mem_filter.mp hx).1
  have split_sum (f : V → ℝ) : ∑ x ∈ T, f x = ∑ x ∈ A, f x + ∑ x ∈ B, f x :=
    (sum_filter_add_sum_filter_not T (fun x => G.dist u x = 3) f).symm
  have zero (x : V) (hx : x ∈ A) : ∑ y ∈ A, farBit G x y = 0 := by
    apply sum_eq_zero
    intro y hy
    exact ite_eq_right (ht u hu x (ha x hx).1 y (ha y hy).1 (ha x hx).2 (ha y hy).2)
  have smaller : (∑ x ∈ A, ∑ y ∈ T, farBit G x y) ≤
      ∑ x ∈ B, ∑ y ∈ T, farBit G x y := by
    calc
      _ = ∑ x ∈ A, ∑ y ∈ B, farBit G x y := by
        refine sum_congr rfl fun x hx => ?_
        rw [split_sum,zero x hx,zero_add]
      _ = ∑ y ∈ B, ∑ x ∈ A, farBit G y x := by
        rw [sum_comm]
        exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by
          unfold farBit
          rw [G.dist_comm]
      _ ≤ _ := by
        refine sum_le_sum fun y _ => ?_
        rw [split_sum (farBit G y)]
        apply le_add_of_nonneg_right
        exact sum_nonneg fun x _ => by unfold farBit; split <;> norm_num
  have upper : (∑ x ∈ B, ∑ y ∈ T, farBit G x y) ≤ (T.card^2/4 : ℕ) := by
    calc
      _ ≤ ∑ _x ∈ B, (A.card : ℝ) := by
        refine sum_le_sum fun x hx => ?_
        unfold farBit
        rw [sum_boole]
        exact Nat.cast_le.mpr (hmax x (hb x hx))
      _ = ((B.card*A.card:ℕ):ℝ) := by rw [sum_const,nsmul_eq_mul,Nat.cast_mul]
      _ ≤ _ := by
        have hcard : B.card + A.card = T.card := by
          rw [add_comm]
          exact card_filter_add_card_filter_not (s:=T) (fun x => G.dist u x = 3)
        have h := TerminalLaw.product_le_quarter_sq B.card A.card
        rw [hcard] at h
        exact Nat.cast_le.mpr h
  rw [split_sum]
  linarith

variable [Fintype V] [DecidableRel G.Adj]

/-- Every uncovered peak lies within two steps of every point in the cover. -/
theorem outside_to_cover (conn : G.Connected) (hc : G.IsVertexCover C)
    (cap : Capacity G C 2) (pu : IsPeak G u) (hu : u ∉ C) (hv : v ∈ C) :
    G.dist u v ≤ 2 := by
  by_contra hn
  obtain ⟨a,b,ha,hb,hne,hnab⟩ := peak_fork conn pu (show 2 ≤ G.dist u v by omega)
  have hca := (hc ha).resolve_left hu
  have hcb := (hc hb).resolve_left hu
  have hva : v ≠ a := by
    intro he
    subst v
    rw [dist_eq_one_iff_adj.mpr ha] at hn
    omega
  have hvb : v ≠ b := by
    intro he
    subst v
    rw [dist_eq_one_iff_adj.mpr hb] at hn
    omega
  rcases pair_dominates conn cap hca hcb hne hnab hv hva hvb with h | h
  · exact no_common conn (show 3 ≤ G.dist u v by omega) ha h.symm
  exact no_common conn (show 3 ≤ G.dist u v by omega) hb h.symm

/-- The subgraph with edges at distance exactly three has no triangle
on any set of uncovered peaks. -/
theorem threeGraph_free (conn : G.Connected) (hc : G.IsVertexCover C)
    (cap : Capacity G C 2) (out : ∀ x ∈ T, x ∉ C) (hp : ∀ x ∈ T, IsPeak G x) :
    ((threeGraph G).induce (↑T : Set V)).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨x,y,z,_,_,_,he⟩ := card_eq_three.mp hs.card_eq
  rw [he] at hs
  obtain ⟨hxy,hxz,hyz⟩ := is3Clique_triple_iff.mp hs
  exact three_peaks_g2 conn hc cap (out x x.property) (out y y.property) (out z z.property)
    (hp x x.property) (hp y y.property) (hp z z.property)
    (show G.dist x y = 3 from hxy).ge (show G.dist x z = 3 from hxz).ge
    (show G.dist y z = 3 from hyz).ge

/-- For t uncovered peaks the total over all ordered pairs is at most
2t(t−1) + 2 floor(t²/4). This also covers zero or one uncovered peak. -/
theorem outside_sum (conn : G.Connected) (hc : G.IsVertexCover C)
    (cap : Capacity G C 2) (out : ∀ x ∈ T, x ∉ C) (hp : ∀ x ∈ T, IsPeak G x) :
    (∑ x ∈ T, ∑ y ∈ T, (G.dist x y : ℝ)) ≤
      2*((T.card:ℝ)*((T.card:ℝ)-1)) + 2*((T.card^2/4 : ℕ):ℝ) := by
  have far : (∑ x ∈ T, ∑ y ∈ T, farBit G x y) ≤ 2*((T.card^2/4 : ℕ):ℝ) := by
    refine far_count T ?_
    intro x hx y hy z hz hxy hxz hyz
    exact three_peaks_g2 conn hc cap (out x hx) (out y hy) (out z hz)
      (hp x hx) (hp y hy) (hp z hz) hxy.ge hxz.ge hyz.ge
  have pair (x : V) (hx : x ∈ T) (y : V) :
      (G.dist x y : ℝ) ≤ 2 + farBit G x y := by
    by_cases h : G.dist x y = 3
    · norm_num [farBit,h]
    have h2 : G.dist x y ≤ 2 := by
      by_contra hn
      have hh := uncovered_pair hc conn cap (hp x hx) (out x hx)
        (show 2 ≤ G.dist x y by omega)
      omega
    rw [farBit,ite_eq_right h,add_zero]
    exact_mod_cast h2
  rw [← TerminalLaw.sum_offDiag_eq T (fun x y => (G.dist x y:ℝ)) (by simp)]
  calc
    _ ≤ ∑ e ∈ T.offDiag, (2 + farBit G e.1 e.2) :=
      sum_le_sum fun e he => pair _ (mem_offDiag.mp he).1 _
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, TerminalLaw.card_offDiag_real,
        TerminalLaw.sum_offDiag_eq T (farBit G) (by intro x; simp [farBit])]
      linarith

#print axioms threeGraph_free
#print axioms far_count
#print axioms outside_to_cover
#print axioms outside_sum
end Centers.Cover
