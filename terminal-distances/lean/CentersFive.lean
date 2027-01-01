import CentersPack
import CentersTransfer
import Mathlib.Tactic.Linarith

/-! From the three-peak perimeter inequality to the improved mean
for at least five peaks. The perimeter assumption is isolated so the
earlier formal proof can be imported separately. -/

namespace Centers
open SimpleGraph Finset
variable {V : Type*} {G : SimpleGraph V} {C : Set V} {g : ℕ}

def Perimeter (G : SimpleGraph V) (S : Finset V) (g : ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z →
    G.dist x y + G.dist x z + G.dist y z + 3 ≤ 6*g

/-- On five vertices, sum the six triangles containing exactly one
of x,y. Every edge except xy occurs twice. -/
theorem five_pair (S : Finset V) (hs : S.card = 5) (ht : Perimeter G S g)
    (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S) (hxy : x ≠ y) :
    2*g-1-(10*(2*g-1)-((∑ u ∈ S, ∑ v ∈ S, G.dist u v)+1)/2) ≤ G.dist x y := by
  classical
  have hyx : y ∈ S.erase x := mem_erase.mpr ⟨hxy.symm, hy⟩
  have hcard : ((S.erase x).erase y).card = 3 := by
    rw [card_erase_of_mem hyx,card_erase_of_mem hx,hs]
  obtain ⟨a,b,c,hab,hac,hbc,he⟩ := card_eq_three.mp hcard
  have hmem (z : V) (hz : z ∈ ({a,b,c} : Finset V)) :
      z ∈ S ∧ x ≠ z ∧ y ≠ z := by
    rw [← he] at hz
    obtain ⟨hzy,hz'⟩ := mem_erase.mp hz
    obtain ⟨hzx,hzs⟩ := mem_erase.mp hz'
    exact ⟨hzs,hzx.symm,hzy.symm⟩
  obtain ⟨ha,hxa,hya⟩ := hmem a (by simp)
  obtain ⟨hb,hxb,hyb⟩ := hmem b (by simp)
  obtain ⟨hc,hxc,hyc⟩ := hmem c (by simp)
  have t1 := ht x hx a ha b hb hxa hxb hab
  have t2 := ht x hx a ha c hc hxa hxc hac
  have t3 := ht x hx b hb c hc hxb hxc hbc
  have t4 := ht y hy a ha b hb hya hyb hab
  have t5 := ht y hy a ha c hc hya hyc hac
  have t6 := ht y hy b hb c hc hyb hyc hbc
  have hs' : S = insert x (insert y {a,b,c}) := by
    rw [← he,insert_erase hyx,insert_erase hx]
  rw [hs']
  simp [hxy,hxa,hxb,hxc,hya,hyb,hyc,hab,hac,hbc]
  rw [G.dist_comm (u:=y) (v:=x),G.dist_comm (u:=a) (v:=x),G.dist_comm (u:=a) (v:=y),
    G.dist_comm (u:=b) (v:=x),G.dist_comm (u:=b) (v:=y),G.dist_comm (u:=b) (v:=a),
    G.dist_comm (u:=c) (v:=x),G.dist_comm (u:=c) (v:=y),G.dist_comm (u:=c) (v:=a),
    G.dist_comm (u:=c) (v:=b)]
  omega

variable [Fintype V] [DecidableRel G.Adj]

/-- Integer form of the five-peak improvement, with ordered distances. -/
theorem five_total (hg : 2 ≤ g) (hc : G.IsVertexCover C) (hconn : G.Connected)
    (hcap : ∀ T : Finset V, (↑T : Set V) ⊆ C → G.IsIndepSet T → T.card ≤ g)
    (S : Finset V) (hs : S.card = 5) (hp : ∀ x ∈ S, IsPeak G x)
    (ht : Perimeter G S g) :
    5*(∑ x ∈ S, ∑ y ∈ S, G.dist x y) + 92 ≤ 192*g := by
  have h := five_separation hg hc hconn hcap S hs hp (five_pair S hs ht)
  omega

omit [Fintype V] [DecidableRel G.Adj] in
/-- Removing each vertex once counts each ordered pair n−2 times. -/
theorem lift_five (d : V → V → ℝ) (hd : ∀ i, d i i = 0)
    (hsym : ∀ i j, d i j = d j i) (M : ℝ)
    (S : Finset V) (hs : 5 ≤ S.card)
    (hbase : ∀ T : Finset V, T ⊆ S → T.card = 5 →
      (∑ i ∈ T, ∑ j ∈ T, d i j) ≤ 20*M) :
    (∑ i ∈ S, ∑ j ∈ S, d i j) ≤ (S.card:ℝ)*((S.card:ℝ)-1)*M := by
  classical
  by_cases hn : S.card = 5
  · have h := hbase S (by rfl) hn
    rw [hn]
    norm_num
    linarith
  let D := ∑ i ∈ S, ∑ j ∈ S, d i j
  have row (x : V) (hx : x ∈ S) :
      D - 2 * (∑ j ∈ S, d x j) ≤ ((S.card:ℝ)-1)*((S.card:ℝ)-2)*M := by
    have hc : (S.erase x).card = S.card-1 := card_erase_of_mem hx
    have h := lift_five d hd hsym M (S.erase x) (by omega)
      (fun T hT => hbase T (hT.trans (erase_subset _ _)))
    rw [hc, Nat.cast_sub (by omega), Nat.cast_one, sum_erase_eq_sub hx] at h
    simp_rw [sum_erase_eq_sub hx, sum_sub_distrib, hd] at h
    have he : (∑ j ∈ S, d j x) = ∑ j ∈ S, d x j :=
      sum_congr rfl fun j _ => hsym j x
    rw [he] at h
    unfold D
    linarith
  have total := sum_le_sum (s:=S) row
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, sum_const, nsmul_eq_mul] at total
  have hk : (5:ℝ) ≤ S.card := by exact_mod_cast hs
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < S.card-2 by linarith)
  unfold D at total
  linarith
termination_by S.card
decreasing_by omega

/-- Five-set improvement for all orders at least five, assuming a common
perimeter bound and a capacity-g cover. -/
theorem improved_peak_average (hg : 2 ≤ g) (hc : G.IsVertexCover C) (hconn : G.Connected)
    (hcap : ∀ T : Finset V, (↑T : Set V) ⊆ C → G.IsIndepSet T → T.card ≤ g)
    (S : Finset V) (hs : 5 ≤ S.card) (hp : ∀ x ∈ S, IsPeak G x)
    (ht : Perimeter G S g) :
    Terminals.terminalAverage G S ≤ 2*(g:ℝ)-1 - 2*((g:ℝ)-1)/25 := by
  have hs' : (5:ℝ) ≤ S.card := by exact_mod_cast hs
  unfold Terminals.terminalAverage
  rw [div_le_iff₀ (mul_pos (by linarith : 0 < (S.card:ℝ)) (by linarith)),mul_comm _ ((S.card:ℝ)*_)]
  apply lift_five (fun i j => (G.dist i j:ℝ)) (by simp)
    (fun i j => by rw [G.dist_comm]) _ S hs
  intro T hsub hcard
  have ht' : Perimeter G T g := by
    intro x hx y hy z hz
    exact ht x (hsub hx) y (hsub hy) z (hsub hz)
  have ht5 := five_total hg hc hconn hcap T hcard (fun x hx => hp x (hsub hx)) ht'
  have hre := (Nat.cast_le (α:=ℝ)).mpr ht5
  push_cast at hre
  linarith

#print axioms five_pair
#print axioms five_total
#print axioms lift_five
#print axioms improved_peak_average
end Centers
