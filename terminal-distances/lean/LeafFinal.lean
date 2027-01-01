import LeafCost
import LeafArith
import LeafPair
import LeafMap
import Finale
namespace Centers
open SimpleGraph TerminalLaw Terminals Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S : Finset V}

theorem peak_uniform (conn : G.Connected) {m : ℕ} (cap : coverMin G ≤ m+1)
    (hk : 2 ≤ S.card) (hp : ∀ x ∈ S, IsPeak G x) :
    terminalAverage G S ≤ 8/3 + 3*(m:ℝ)*balancedFactor S.card := by
  classical
  by_cases small : m ≤ 2 ∨ S.card ≤ 4
  · linarith only [Cover.regime conn cap hk small hp]
  push Not at small
  have pm : 1 ≤ m := by omega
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
    simp only [Bool.false_eq_true,filter_false,card_empty] at H
    exact leaf_arith _ 0 S.card m pk pm (by omega) _ H
  have size : J.card=m+1 := by omega
  have maximal : MaxC G C J :=
    fun T sc ii => (mx T sc ii).trans (by omega)
  obtain ⟨a,ha,b,hb,ab,la,lb⟩ := two_leaf linked (by omega)
  obtain ⟨z,hz,eq,p,T,pa,pd,ts,count⟩ := leaf_map conn hc sub ind maximal near far S hp ha hb ab
  have rem : Linked G (J.erase z) := by rcases eq with rfl|rfl <;> assumption
  obtain ⟨P,mass,hu⟩ := last conn linked hz rem size pm p pa
  have H := pay conn p (fun x => decide (p x=z)) ts pd P mass hu
  simp only [decide_eq_true_eq] at H
  exact leaf_arith _ _ _ m pk pm count _ H

#print axioms peak_uniform
end
end Centers
