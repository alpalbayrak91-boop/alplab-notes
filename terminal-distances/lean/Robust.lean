import EqMain

/-! A graph-level robustness alternative. The exceptional set is fixed before
    the weights are specified. Its mass is controlled by twice the defect. -/
namespace Terminals.Tight
open SimpleGraph TerminalLaw Finset Stability Centers
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
universe u v
variable {V : Type u} {G : SimpleGraph V} {I : Type v}

def defect (G : SimpleGraph V) (h : ℕ) (pairs : Finset I) (x y : I → V)
    (w : I → ℝ) (M : ℝ) :=
  3*(∑ i ∈ pairs, w i)+3*((h-1:ℕ):ℝ)*M - (∑ i ∈ pairs, w i * (G.dist (x i) (y i) : ℝ))

def costCap (pairs : Finset I) (x y : I → V) (w : I → ℝ) (M : ℝ) :=
  ∀ c : V → Bool, ∑ i ∈ pairs, w i * sep c (x i) (y i) ≤ M

def savings (G : SimpleGraph V) (h : ℕ) :=
  ∀ (I : Type v) (pairs : Finset I) (x y : I → V) (w : I → ℝ) (M : ℝ),
    (∀ i ∈ pairs, 0 ≤ w i) → costCap pairs x y w M →
      2*M - (∑ i ∈ pairs, w i) ≤ defect G h pairs x y w M

open scoped Classical in
def errorWeight (G : SimpleGraph V) (L : List (V → Bool)) (pairs : Finset I)
    (x y : I → V) (w : I → ℝ) :=
  ∑ i ∈ pairs, if (G.dist (x i) (y i):ℝ)=3+3*steps L (x i) (y i) then 0 else w i

def controls (G : SimpleGraph V) (h : ℕ) (L : List (V → Bool)) :=
  ∀ (I : Type v) (pairs : Finset I) (x y : I → V) (w : I → ℝ) (M : ℝ),
    (∀ i ∈ pairs, 0 ≤ w i) → costCap pairs x y w M →
      errorWeight G L pairs x y w ≤ 2*defect G h pairs x y w M

lemma save_case (conn : G.Connected) {J : Finset V} {h b : ℕ}
    (far : ∀ v : V, ∃ w ∈ J, G.dist v w ≤ 2)
    (dj : Dom G (↑J : Set V) 0 b) (hs : b+2 ≤ 3*(h-1)) : savings.{u,v} G h := by
  intro I pairs x y w M hw bound
  classical
  choose f hf hd using far
  have lift : Dom G Set.univ 4 b := by
    obtain ⟨P,hm,hu⟩ := dj
    refine ⟨P.pull f,hm,?_⟩
    intro a _ c _
    have h1 := conn.dist_triangle (u:=a) (v:=f a) (w:=c)
    have h2 := conn.dist_triangle (u:=f a) (v:=f c) (w:=c)
    have h3 := hd c
    rw [G.dist_comm] at h3
    have h4 := hd a
    have hdist : (G.dist a c : ℝ) ≤ 4 + G.dist (f a) (f c) := by
      exact_mod_cast (show G.dist a c ≤ 4 + G.dist (f a) (f c) by omega)
    have hz := hu (f a) (hf a) (f c) (hf c)
    rw [Mix.pull_val]
    norm_num at hz ⊢
    linarith

  have hM : 0 ≤ M := by simpa [sep] using bound (fun _ => false)
  have hb : (b:ℝ)+2 ≤ 3*((h-1:ℕ):ℝ) := by exact_mod_cast hs
  have hm := mul_le_mul_of_nonneg_right hb hM
  have hu := lift.linear pairs x y w hw bound
  norm_num at hu
  unfold defect
  linarith

lemma step_int (L : List (V → Bool)) (x y : V) : ∃ n : ℕ, steps L x y = n := by
  induction L with
  | nil => exact ⟨0,by simp [steps]⟩
  | cons c L ih =>
    obtain ⟨n,e⟩ := ih
    change ∃ r : ℕ, sep c x y + steps L x y = r
    rw [e]
    unfold sep
    split
    · exact ⟨n,by ring⟩
    · exact ⟨n+1,by push_cast;ring⟩

lemma broken {d : ℕ} {a : ℝ} {x y : V} {L : List (V → Bool)}
    (up : (d:ℝ) ≤ 3+a)
    (split : a = 3*steps L x y ∨ ∃ n : ℕ, a = n+3/2)
    (miss : ¬(d:ℝ)=3+3*steps L x y) :
    1 ≤ 2*(3+a-d) := by
  rcases split with e|⟨n,e⟩
  · obtain ⟨n,hn⟩ := step_int L x y
    rw [hn] at miss e
    rw [e] at up ⊢
    have d1 : d < 3+3*n := by exact_mod_cast lt_of_le_of_ne up miss
    have z : (d:ℝ)+1 ≤ 3+3*(n:ℝ) := by exact_mod_cast d1
    linarith
  · rw [e] at up ⊢
    have d1 : 2*d ≤ 9+2*n := by
      exact_mod_cast (show 2*(d:ℝ) ≤ 9+2*(n:ℝ) by linarith)
    have z : (d:ℝ) ≤ 4+(n:ℝ) := by exact_mod_cast (show d ≤ 4+n by omega)
    linarith

theorem control_case {C : Set V} {h : ℕ} (conn : G.Connected) (hc : G.IsVertexCover C)
    [Fintype V] [Nontrivial V] (record : Record G C (h-1)) :
    ∃ L, List.length L = h-1 ∧ laminar univ L ∧ controls.{u,v} G h L := by
  obtain ⟨p,hp,_,hr,_⟩ := retract conn hc
  obtain ⟨L,P,hl,lam,_,mass,dom⟩ := record univ p hp
  have up (a b : V) : (G.dist a b:ℝ) ≤ 3+P.val a b := by
    have u := conn.dist_triangle (u:=a) (v:=p a) (w:=b)
    have v := conn.dist_triangle (u:=p a) (v:=p b) (w:=b)
    have e := hr b
    rw [G.dist_comm] at e
    have d : (G.dist a b:ℝ) ≤ 2+(G.dist (p a) (p b):ℝ) := by
      exact_mod_cast (show G.dist a b ≤ 2+G.dist (p a) (p b) by have := hr a;omega)
    linarith [(dom a b).1]

  refine ⟨L,hl,lam,?_⟩
  intro I pairs x y w M hw bound
  have cost := mass_cost pairs x y w M bound P
  rw [mass] at cost
  have H : errorWeight G L pairs x y w ≤
      ∑ i ∈ pairs, 2*(3*w i+w i*P.val (x i) (y i)- w i*(G.dist (x i) (y i):ℝ)) := by
    apply sum_le_sum
    intro i hi
    split
    · linarith only [mul_le_mul_of_nonneg_left (up (x i) (y i)) (hw i hi)]
    · rename_i miss
      have b := broken (up _ _) (dom _ _).2 miss
      linarith only [mul_le_mul_of_nonneg_left b (hw i hi)]
  rw [←mul_sum,sum_sub_distrib,sum_add_distrib,←mul_sum] at H
  unfold defect
  linarith only [cost,H]

theorem robust [Fintype V] [Nontrivial V] (conn : G.Connected)
    {h : ℕ} (cap : coverMin G ≤ h) :
    savings.{u,v} G h ∨ ∃ L, List.length L = h-1 ∧ laminar univ L ∧ controls.{u,v} G h L := by
  classical
  obtain ⟨C,hc,m⟩ := exists_min_cover G
  obtain ⟨J,ne,sub,ind,near,far,L⟩ := Centers.exists_centers hc conn
  have nh := Finset.card_pos.mpr ne
  have hh := (card_le_induced sub ind).trans (m.le.trans cap)

  by_cases saved : savings.{u,v} G h
  · exact .inl saved
  right
  have no {b : ℕ} (dj : Dom G (↑J : Set V) 0 b) (hs : b+2 ≤ 3*(h-1)) : False :=
    saved (save_case conn far dj hs)
  by_cases lt : J.card < h
  · exact (no (spare_card conn L ne) (by omega)).elim
  have mx : MaxC G C J :=
    fun T sc ii => (card_le_induced sc ii).trans (by omega)
  apply control_case conn hc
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
#print axioms robust
end
end Terminals.Tight
