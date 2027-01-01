import EqCost
import EqStrict
import EqSpare
import EqPair
import EqBags
/-! Exact characterization by h−1 compatible cuts, with multiplicity.
    The parameter h can be any upper bound for the cover minimum. -/
namespace Terminals.Tight
open SimpleGraph TerminalLaw Finset Stability Centers
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
universe u v
variable {V : Type u} {G : SimpleGraph V} {I : Type v}

theorem equality_iff [Fintype V] [Nontrivial V] (conn : G.Connected)
    {h : ℕ} (cap : coverMin G ≤ h)
    (pairs : Finset I) (x y : I → V) (w : I → ℝ) (M : ℝ)
    (hw : ∀ i ∈ pairs, 0 ≤ w i) (hne : ∀ i ∈ pairs, x i ≠ y i)
    (pos : 0 < ∑ i ∈ pairs, w i)
    (bound : ∀ L : V → Bool, ∑ i ∈ pairs, w i * sep L (x i) (y i) ≤ M) :
    (∑ i ∈ pairs, w i * (G.dist (x i) (y i) : ℝ)) = 3*(∑ i ∈ pairs, w i)+3*((h-1:ℕ):ℝ)*M ↔
    ∃ L, List.length L = h-1 ∧ laminar univ L ∧ OptimalList G pairs x y w M L := by
  classical
  constructor
  case mpr =>
    rintro ⟨L,hl,_,tight,optimal⟩
    rw [value pairs x y w hw L tight, (cost_iff pairs x y w M hw bound L).2.mpr optimal, hl]
    ring
  intro eq
  obtain ⟨C,hc,m⟩ := exists_min_cover G
  obtain ⟨J,ne,sub,ind,near,far,L⟩ := Centers.exists_centers hc conn
  have nh := Finset.card_pos.mpr ne
  have hh := (card_le_induced sub ind).trans (m.le.trans cap)
  have no {b : ℕ} (dj : Dom G (↑J : Set V) 0 b) (hs : b+2 ≤ 3*(h-1)) : False :=
    (Tree.strict_cheap conn far dj hs pairs x y w M hw hne pos bound).ne eq
  by_cases lt : J.card < h
  · exact (no (spare_card conn L ne) (by omega)).elim
  have mx : MaxC G C J :=
    fun T sc ii => (card_le_induced sc ii).trans (by omega)
  refine necessity conn hc ?_ pairs x y w M hw bound eq
  rw [show h=J.card by omega]
  by_cases close : ∃ a ∈ J, ∃ b ∈ J, a ≠ b ∧ G.dist a b ≤ 2
  · obtain ⟨a,ha,b,hb,ab,d⟩ := close
    by_cases single : Singly G J {a,b}
    · apply add_bags conn hc sub ind mx near
        (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb))
        (Finset.insert_nonempty _ _) single
      rw [show ({a,b} : Finset V).card = 2 by simp [ab]]
      exact pair_start conn sub ind mx ab ha hb d single
    have size : 2 ≤ J.card := by
      have j := Finset.card_le_card (show ({a,b}:Finset V) ⊆ J from
        Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb))
      simpa [ab] using j
    exfalso
    refine no (spare_two conn L ha hb ab d ?_) (by omega)
    unfold Singly at single
    push Not at single
    obtain ⟨y,hy,ny,j,hj,dj,nj⟩ := single
    have na : y ≠ a := fun e => ny (by simp [e])
    have nb : y ≠ b := fun e => ny (by simp [e])
    exact ⟨j,hj,y,hy,nj,by rwa [G.dist_comm],na,nb⟩
  · apply one_bag conn hc sub ind mx near ne
    intro x hx y hy d
    by_contra e
    exact close ⟨x,hx,y,hy,Ne.symm e,d⟩
#print axioms equality_iff
end
end Terminals.Tight
