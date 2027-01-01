import CentersTwo
import Main

/-! Sharp upper bound at cover capacity two and a quantitative loss
when some marked peaks are outside the chosen cover. -/
namespace Centers.Cover
open SimpleGraph Centers.Four Terminals Finset

/-- Each square is zero or one modulo four, according to parity. -/
theorem square_div_four (k : ℕ) :
    (k:ℝ)^2 = 4*((k^2/4 : ℕ):ℝ) + ((k%2:ℕ):ℝ) := by
  have he : k^2 = 4*(k^2/4) + k%2 := by
    obtain ⟨n,h | h⟩ : ∃ n : ℕ, k = 2*n ∨ k = 2*n+1 := ⟨k/2, by omega⟩
    · subst k
      rw [show (2*n)^2 = 4*(n*n) by ring]
      omega
    · subst k
      rw [show (2*n+1)^2 = 4*(n*(n+1))+1 by ring]
      omega
  exact_mod_cast he

/-- Joining the bounds for covered, mixed and uncovered pairs costs
at least t(c+1)−1 ordered distance units, including rounding. -/
theorem block_arithmetic (c t k : ℕ) (hk : c+t = k) :
    (c:ℝ)*(c-1) + 6*((c^2/4:ℕ):ℝ) + 4*c*t +
      2*((t:ℝ)*(t-1)) + 2*((t^2/4:ℕ):ℝ) + t*((c:ℝ)+1) ≤
      (k:ℝ)*(k-1) + 6*((k^2/4:ℕ):ℝ) + 1 := by
  have h : 3*(k%2) ≤ 3*(c%2) + (t%2) + 2 := by omega
  have h' : (3:ℝ)*((k%2:ℕ):ℝ) ≤
      3*((c%2:ℕ):ℝ) + ((t%2:ℕ):ℝ) + 2 := by exact_mod_cast h
  have hs : (k:ℝ)^2 = ((c:ℝ)+t)^2 := by rw [← hk,Nat.cast_add]
  have he : (k:ℝ) = (c:ℝ)+t := by rw [← hk,Nat.cast_add]
  linarith only [he,h',hs,square_div_four c,square_div_four t,square_div_four k]

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {C : Set V} {S : Finset V}

omit [DecidableRel G.Adj] [Fintype V] in
theorem split_distance [DecidableEq V] (A B : Finset V) (hs : S = A ∪ B) (hd : Disjoint A B)
    :
    (∑ x ∈ S, ∑ y ∈ S, (G.dist x y : ℝ)) =
      (∑ x ∈ A, ∑ y ∈ A, (G.dist x y : ℝ)) +
      2*(∑ x ∈ B, ∑ y ∈ A, (G.dist x y : ℝ)) +
      (∑ x ∈ B, ∑ y ∈ B, (G.dist x y : ℝ)) := by
  have he : (∑ x ∈ A, ∑ y ∈ B, (G.dist x y : ℝ)) =
      (∑ y ∈ B, ∑ x ∈ A, (G.dist y x : ℝ)) := by
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [dist_comm]
  rw [hs]
  simp only [sum_union hd, sum_add_distrib, he]
  ring

/-- Ordered distance loss for any partition of the terminals into
covered vertices A and uncovered peaks B. -/
theorem two_loss [Nontrivial V] [DecidableEq V] (conn : G.Connected)
    (hc : G.IsVertexCover C) (cap : Capacity G C 2)
    (A B : Finset V) (hs : S = A ∪ B) (hd : Disjoint A B)
    (ha : (↑A : Set V) ⊆ C) (hb : ∀ x ∈ B, x ∉ C)
    (hp : ∀ x ∈ B, IsPeak G x) :
    (∑ x ∈ S, ∑ y ∈ S, (G.dist x y : ℝ)) + B.card*((A.card:ℝ)+1) ≤
      (S.card:ℝ)*(S.card-1) + 6*((S.card^2/4:ℕ):ℝ) + 1 := by
  have inside := (on_cover conn C hc 2 cap).ordered_sum A ha
  rw [TerminalLaw.card_offDiag_real] at inside
  norm_num at inside
  have outside := outside_sum conn hc cap hb hp
  have cross : (∑ x ∈ B, ∑ y ∈ A, (G.dist x y : ℝ)) ≤
      (B.card:ℝ) * ((A.card:ℝ)*2) := by
    calc
      _ ≤ ∑ _x ∈ B, ∑ _y ∈ A, (2:ℝ) := by
        refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
        exact_mod_cast outside_to_cover conn hc cap (hp x hx) (hb x hx) (ha hy)
      _ = _ := by simp only [sum_const,nsmul_eq_mul]
  have hc' : A.card + B.card = S.card := by rw [hs,card_union_of_disjoint hd]
  rw [split_distance A B hs hd]
  linarith only [inside,outside,cross,block_arithmetic A.card B.card S.card hc']

/-- If a marked peak is outside the cover then the endpoint-corrected
bound is strict. Covered terminals require no degree assumption. -/
theorem h_two (conn : G.Connected) (hc : G.IsVertexCover C)
    (cap : Capacity G C 2) (hk : 2 ≤ S.card)
    (hp : ∀ x ∈ S, x ∉ C → IsPeak G x) :
    terminalAverage G S ≤ 1 + 3*balancedFactor S.card ∧
    (¬ (↑S : Set V) ⊆ C → terminalAverage G S < 1 + 3*balancedFactor S.card) := by
  classical
  obtain ⟨x,_,y,_,hne⟩ := one_lt_card.mp hk
  let _ : Nontrivial V := ⟨⟨x,y,hne⟩⟩
  by_cases hall : (↑S : Set V) ⊆ C
  · refine ⟨?_,fun h => False.elim (h hall)⟩
    simpa [balancedFactor,terminalAverage] using (on_cover conn C hc 2 cap).average S hk hall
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
  have loss : (1:ℝ) < B.card*((A.card:ℝ)+1) := by
    have h1 : (1:ℝ) ≤ B.card := by exact_mod_cast hB
    have h2 : (2:ℝ) ≤ (A.card:ℝ)+B.card := by exact_mod_cast (show 2 ≤ A.card + B.card by omega)
    nlinarith [Nat.cast_nonneg (α:=ℝ) A.card]
  have hlim := two_loss conn hc cap A B he hd ha hb
    (fun z hz => hp z (mem_filter.mp hz).1 (hb z hz))
  have hk' : (2:ℝ) ≤ S.card := by exact_mod_cast hk
  have hpos : (0:ℝ) < (S.card:ℝ)*((S.card:ℝ)-1) :=
    mul_pos (by linarith) (by linarith)
  have hstrict : terminalAverage G S < 1 + 3*balancedFactor S.card := by
    unfold terminalAverage balancedFactor
    rw [div_lt_iff₀ hpos,add_mul,mul_assoc (3:ℝ),div_mul_cancel₀ _ hpos.ne']
    linarith only [loss,hlim]
  exact ⟨hstrict.le,fun _ => hstrict⟩

/-- At cover minimum two, attaining the bound forces the entire marked
set into every minimizing vertex cover. -/
theorem h_two_min (conn : G.Connected) (h : coverMin G = 2)
    (hk : 2 ≤ S.card) (hp : ∀ x ∈ S, IsPeak G x) :
    terminalAverage G S ≤ 1 + 3*balancedFactor S.card ∧
    (terminalAverage G S = 1 + 3*balancedFactor S.card →
      ∀ D : Set V, G.IsVertexCover D → (G.induce D).indepNum = 2 → (↑S : Set V) ⊆ D) := by
  have use_cover (D : Set V) (hd : G.IsVertexCover D) (he : (G.induce D).indepNum = 2) :=
    h_two conn hd (fun _ hsub hind => (card_le_induced hsub hind).trans he.le) hk
      (fun x hx _ => hp x hx)
  obtain ⟨D,hd,he⟩ := exists_min_cover G
  refine ⟨(use_cover D hd (he.trans h)).1,?_⟩
  intro eq E hE he'
  by_contra hn
  exact ((use_cover E hE he').2 hn).ne eq

#print axioms block_arithmetic
#print axioms two_loss
#print axioms h_two
#print axioms h_two_min
end Centers.Cover
