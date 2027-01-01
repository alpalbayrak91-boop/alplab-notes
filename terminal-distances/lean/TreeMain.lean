import TreeSpare
import TreePair
import TreeBags
import CardinalStability

namespace Terminals.Tree
open SimpleGraph Centers TerminalLaw Finset Stability STBudget
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
universe u
variable {V : Type u} {G : SimpleGraph V} {S : Finset V} {h : ℕ}

def Ledger (G : SimpleGraph V) (S : Finset V) (h : ℕ) :=
  ∃ L : List (V → Bool), L.length < h ∧ laminar S L ∧
    ((h:ℝ)-1-L.length)*K S.card + 2*(L.map (loss S)).sum ≤ deficit G S h ∧
    ∀ x y, (G.dist x y:ℝ) ≤ 4 + 3*steps L x y

lemma unlock (conn : G.Connected) {A : Set V} {a u b l r : ℕ}
    (c : Cert G A a u b l) (p : V → V) (pa : ∀ x, p x ∈ A)
    (rad : ∀ x, G.dist x (p x) ≤ r) (hk : 4 ≤ S.card) (hh : 1 ≤ h)
    (hl : l < h) (hu : 2*r + u ≤ 4)
    (case0 : (l+1=h ∧ 2*r+a=3 ∧ b=3*l) ∨
      (2*r+a=4 ∧ b+2 ≤ 3*(h-1) ∧ 2*l ≤ b ∧ b ≤ 3*l)) : Ledger G S h := by
  obtain ⟨L,le,lam,_,up,cost⟩ := c S p pa
  have tri (x y : V) : (G.dist x y:ℝ) ≤ 2*r+(G.dist (p x) (p y):ℝ) := by
    have H := conn.dist_triangle (u:=x) (v:=p x) (w:=p y)
    have H' := conn.dist_triangle (u:=x) (v:=p y) (w:=y)
    rw [G.dist_comm (u:=p y) (v:=y)] at H'
    exact_mod_cast (show G.dist x y ≤ 2*r+G.dist (p x) (p y) from by
      have rx := rad x
      have := rad y
      omega)
  refine ⟨L,by omega,lam,?_,?_⟩
  · have H : STBudget.dist G S ≤ 2*r*(S.offDiag.card:ℝ) + total a G S p := by
      calc
        _ ≤ ∑ e ∈ S.offDiag, (2*(r:ℝ)+max (a:ℝ) (G.dist (p e.1) (p e.2):ℝ)) :=
          sum_le_sum fun i _ => (tri i.1 i.2).trans (add_le_add le_rfl (le_max_right _ _))
        _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_comm]; rfl
    apply STBudget.budget G S h L hk hh (by omega)
    rw [le]
    rcases case0 with ⟨lh,ra,bl⟩ | ⟨ra,rest⟩
    · refine .inl ⟨lh,?_⟩
      have r1 : 2*(r:ℝ)+a=3 := by exact_mod_cast ra
      have b1 : (b:ℝ)=3*(h-1:ℝ) := by rw [bl,←lh];push_cast;ring
      rw [b1] at cost
      linarith only [H,cost,congrArg (· * (S.offDiag.card:ℝ)) r1]
    refine .inr ⟨b,?_,rest⟩
    have r1 : 2*(r:ℝ)+a=4 := by exact_mod_cast ra
    linarith only [H,cost,congrArg (· * (S.offDiag.card:ℝ)) r1]
  · have hu' : 2*(r:ℝ)+u ≤ 4 := by exact_mod_cast hu
    intro x y
    linarith only [tri x y,up x y,hu']

theorem ledger [Finite V] [Nontrivial V] (conn : G.Connected)
    (hk : 4 ≤ S.card) (cap : coverMin G ≤ h) : Ledger G S h := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨C,hc,m⟩ := exists_min_cover G
  obtain ⟨J,ne,sub,ind,near,far,L⟩ := Centers.exists_centers hc conn
  have nh := Finset.card_pos.mpr ne
  have hh := (card_le_induced sub ind).trans (m.le.trans cap)
  have cheap (ch : Cheap G J h) : Ledger G S h := by
    choose p pa pd using far
    obtain ⟨b,c,v⟩ := ch
    exact unlock conn c p pa pd hk (by omega) (by omega) (by decide) (.inr ⟨rfl,v⟩)
  by_cases lt : J.card < h
  · exact cheap (spare_card conn L ne ind lt)
  have mx : MaxC G C J :=
    fun T sc ii => (card_le_induced sc ii).trans (by omega)
  have base (c : Cert G C 1 2 (3*(J.card-1)) (J.card-1)) : Ledger G S h := by
    obtain ⟨f,fc,_,fd,_⟩ := retract conn hc
    exact unlock conn c f fc fd hk (by omega) (by omega) (by decide) (.inl ⟨by omega,rfl,rfl⟩)
  by_cases close : ∃ a ∈ J, ∃ b ∈ J, a ≠ b ∧ G.dist a b ≤ 2
  · obtain ⟨a,ha,b,hb,ab,d⟩ := close
    by_cases single : Singly G J {a,b}
    · apply base
      apply add_bags conn hc sub ind mx near
        (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb))
        (Finset.insert_nonempty _ _) single
      rw [show ({a,b} : Finset V).card = 2 by simp [ab]]
      exact pair_start conn sub ind mx ab ha hb d single
    apply cheap
    rw [show h=J.card by omega]
    apply spare_two conn L ind ha hb ab d
    unfold Singly at single
    push Not at single
    obtain ⟨y,hy,ny,j,hj,dj,nj⟩ := single
    have na : y ≠ a := fun e => ny (by simp [e])
    have nb : y ≠ b := fun e => ny (by simp [e])
    exact ⟨j,hj,y,hy,nj,by rwa [G.dist_comm],na,nb⟩
  · apply base
    apply one_bag conn hc sub ind mx near ne
    intro x hx y hy d
    by_contra e
    exact close ⟨x,hx,y,hy,Ne.symm e,d⟩

theorem stability [Finite V] [Nontrivial V] (conn : G.Connected)
    (hk : 4 ≤ S.card) (cap : coverMin G ≤ h) (δ : ℝ) (hd : 0 ≤ δ) (le : δ ≤ 1/12)
    (eq : deficit G S h = W S.card*h*δ^3) :
    Groups G S h δ := by
  obtain ⟨L,hl,lam,bd,up⟩ := ledger conn hk cap
  exact stable conn hk (by omega) hl lam bd (fun x _ y _ => up x y) δ hd le eq

#print axioms ledger
#print axioms stability
end
end Terminals.Tree
