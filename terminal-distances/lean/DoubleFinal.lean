import LeafFinal
import DoubleCost
import DoublePair
import DoubleMap
import DoubleArith

/-! Two terminal leaves. The same maximum over all marked peak sets
    lies between 1 + 3m f and 5/2 + 3m f. -/
namespace Centers
open SimpleGraph TerminalLaw Terminals Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S : Finset V}

lemma sparse_estimate (k m : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) (D : ℝ)
    (H : D ≤ 2*((k:ℝ)*(k-1)) + 2*k*((k:ℝ)-1) +
        3*((m-1:ℕ):ℝ)*(2*((k^2/4:ℕ):ℝ))) :
    D/((k:ℝ)*(k-1)) ≤ 5/2 + 3*(m:ℝ)*balancedFactor k := by
  have n : (2:ℝ) ≤ k := by exact_mod_cast hk
  have p : (0:ℝ) < (k:ℝ)*(k-1) := mul_pos (by linarith) (by linarith)
  unfold balancedFactor
  rw [div_le_iff₀ p,add_mul,mul_assoc (3*_),div_mul_cancel₀ _ p.ne']
  rw [Nat.cast_sub hm, Nat.cast_one] at H
  have q : ((k%2:ℕ):ℝ) ≤ 1 := by exact_mod_cast (show k%2 ≤ 1 by omega)
  linarith only [H,Cover.square_div_four k,q,n]

theorem two_leaf_average (conn : G.Connected) {m : ℕ} (cap : coverMin G ≤ m+1)
    (hk : 2 ≤ S.card) (hp : ∀ x ∈ S, IsPeak G x) :
    terminalAverage G S ≤ 5/2 + 3*(m:ℝ)*balancedFactor S.card := by
  classical
  by_cases small : m ≤ 2 ∨ S.card ≤ 4
  · linarith only [Cover.regime conn cap hk small hp]
  push Not at small
  have pm : 2 ≤ m := by omega
  have pk : 4 ≤ S.card := by omega
  obtain ⟨x,_,y,_,hne⟩ := one_lt_card.mp hk
  let _ : Nontrivial V := ⟨⟨x,y,hne⟩⟩
  obtain ⟨C,hc,mx⟩ := Cover.min_witness G
  obtain ⟨J,ne,sub,ind,near,far,L⟩ := Centers.exists_centers hc conn
  have linked : Linked G J := L
  have top := (mx J sub ind).trans cap
  by_cases ff : J.card ≤ m
  · choose p pa pd using far
    obtain ⟨P,hm,hu⟩ := bare conn linked ne ff p pa
    have H := pay (S:=S) (T:=S) conn p (fun _ => false) (Subset.refl _) (by
      intro x hx;simpa [hx] using pd x) P hm (by intro a b;simpa [sep] using hu a b)
    simp only [Bool.false_eq_true,filter_false,card_empty,Nat.cast_zero,mul_zero,zero_mul,add_zero] at H
    exact sparse_estimate _ m hk (by omega) _ H
  have size : J.card=m+1 := by omega
  have maximal : MaxC G C J :=
    fun F sc ii => (mx F sc ii).trans (by omega)
  obtain ⟨a,ha,b,hb,ab,dom⟩ := double_pair conn linked size pm
  obtain ⟨p,T,U,pa,pd,ts,ut,eu,nearT⟩ := double_map conn hc sub ind maximal near far S hp ha hb ab
  obtain ⟨P,mass,hu⟩ := dom p pa
  let A := S.filter fun x => p x=a
  let B := S.filter fun x => p x=b
  let R := B \ U
  have Ub : U ⊆ B := fun x h => mem_filter.mpr ⟨ts (ut h),(eu x h).1⟩
  have ha0 : Disjoint A R := by
    refine disjoint_left.mpr fun x hx hy => ?_
    exact ab ((mem_filter.mp hx).2.symm.trans (mem_filter.mp (mem_sdiff.mp hy).1).2)
  have no : Disjoint (A ∪ R) T := by
    refine disjoint_left.mpr fun x hx hy => ?_
    rcases mem_union.mp hx with z|z
    · exact (nearT x hy).1 (mem_filter.mp z).2
    exact (mem_sdiff.mp z).2 ((nearT x hy).2 (mem_filter.mp (mem_sdiff.mp z).1).2)
  have allsub : (A ∪ R) ∪ T ⊆ S :=
    union_subset (union_subset (filter_subset _ _) (Subset.trans sdiff_subset (filter_subset _ _))) ts
  have count := card_le_card allsub
  rw [card_union_of_disjoint no,card_union_of_disjoint ha0] at count
  have eq : (B.card:ℝ) = (R.card:ℝ)+U.card := by
    exact_mod_cast (show B.card = R.card+U.card by
      unfold R; rw [card_sdiff_of_subset Ub,Nat.sub_add_cancel (card_le_card Ub)])
  have H := double_cost conn p ab ts ut pd eu P mass hu
  dsimp only at H
  have eq' : ((S.filter fun x => p x=b).card:ℝ) = (R.card:ℝ)+U.card := eq
  rw [eq'] at H
  refine double_arith _ A.card R.card T.card U.card m pk pm count (card_le_card ut) _ ?_
  unfold A
  linarith only [H]

#print axioms two_leaf_average
end
end Centers
