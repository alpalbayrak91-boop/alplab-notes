import First
import CentersTransfer
/-! Global simultaneous cuts for a prescribed vertex cover and for the
    induced bipartite gap. The construction uses no spanning-tree oracle. -/
namespace Terminals
open Centers SimpleGraph TerminalLaw
noncomputable section
set_option autoImplicit false
universe u v
variable {V : Type u} {G : SimpleGraph V} {C : Set V}

theorem on_cover [Finite V] [Nontrivial V] (conn : G.Connected) :
    ∀ C : Set V, G.IsVertexCover C → ∀ h : ℕ,
    (∀ T : Finset V, (↑T : Set V) ⊆ C → G.IsIndepSet T → T.card ≤ h) →
    Dom G C 1 (3*(h-1)) := by
  classical
  let _ := Fintype.ofFinite V
  intro C hc h cap
  obtain ⟨J,ne,sub,ind,near,_,L⟩ := Centers.exists_centers hc conn
  have hh := cap J sub ind
  by_cases lt : J.card < h
  · exact spare_card conn L ne near lt
  have mx : MaxC G C J :=
    fun T sc ii => (cap T sc ii).trans (by omega)
  apply Dom.pad (b:=3*(J.card-1)) _ (by omega)
  by_cases close : ∃ a ∈ J, ∃ b ∈ J, a ≠ b ∧ G.dist a b ≤ 2
  · obtain ⟨a,ha,b,hb,ab,d⟩ := close
    by_cases single : Singly G J {a,b}
    · apply add_bags conn hc sub ind mx near
        (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb))
        (Finset.insert_nonempty _ _) single
      rw [show ({a,b} : Finset V).card = 2 by simp [ab]]
      exact pair_start conn sub ind mx ab ha hb d single
    apply spare_two conn L near ha hb ab d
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

theorem simultaneous [Finite V] [Nontrivial V] (conn : G.Connected) :
    CoverPrinciple G := by
  intro C hc h cap
  obtain ⟨f,fc,_,fd,_⟩ := retract conn hc
  exact lift_base conn (on_cover conn C hc h cap) (fun x => ⟨f x,fc x,fd x⟩)

theorem Dom.normalize {S : Set V} {a b : ℕ} (H : Dom G S a b) :
    ∃ P : Mix V, P.mass = 1 ∧ ∀ x ∈ S, ∀ y ∈ S, (G.dist x y : ℝ) ≤ a + b*P.val x y := by
  obtain ⟨P,hm,hd⟩ := H
  by_cases hb : b=0
  · subst b
    have hz (x y : V) : P.val x y ≤ P.mass := by
      apply Finset.sum_le_sum
      intro i _
      have h := P.pos i
      unfold sep
      split <;> simp [h]
    refine ⟨Mix.atom 1 (fun _ => false), by simp,?_⟩
    intro x hx y hy
    have xx := hd x hx y hy
    have yy := hz x y
    simp only [Nat.cast_zero,zero_mul,add_zero] at hm ⊢
    linarith
  have pb : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero hb
  let Q : Mix V := ⟨P.Ω,P.fintype,fun i => P.w i / b,
      fun i => div_nonneg (P.pos i) pb.le,P.bit⟩
  refine ⟨Q,?_,?_⟩
  · change (∑ i, P.w i / (b:ℝ)) = _
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    change P.mass * (b:ℝ)⁻¹ = _
    rw [hm, mul_inv_cancel₀ pb.ne']
  intro x hx y hy
  have eq : (b:ℝ) * Q.val x y = P.val x y := by
    change (b:ℝ) * (∑ i, (P.w i/b)*sep (P.bit i) x y) = _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, mul_div_cancel₀ _ pb.ne']
  rw [eq]
  exact hd x hx y hy

/-- The same law works on every terminal set, independently of the weights. -/
theorem random_cut [Finite V] [Nontrivial V] (conn : G.Connected) :
    ∃ P : Mix V, P.mass = 1 ∧ ∀ x y, (G.dist x y : ℝ) ≤
      3 + 3*((coverMin G - 1 : ℕ) : ℝ)*P.val x y := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat, Set.mem_univ, true_implies] using (simultaneous conn).at_min.normalize

theorem terminal_bound [Finite V] [Nontrivial V] (conn : G.Connected)
    (S : Finset V) (size : 2 ≤ S.card) :
    terminalAverage G S ≤ 3+3*((coverMin G-1 : ℕ) : ℝ)*balancedFactor S.card ∧
    terminalAverage G S ≤ 3+3*((bipartiteOrder G-G.indepNum-1 : ℕ) : ℝ)*balancedFactor S.card :=
  ⟨(simultaneous conn).average_min S size,(simultaneous conn).average_gap S size⟩

theorem Dom.linear {I : Type v} {a b : ℕ} (H : Dom G Set.univ a b)
    (pairs : Finset I) (x y : I → V) (w : I → ℝ)
    (hw : ∀ i ∈ pairs, 0 ≤ w i) {M : ℝ}
    (cut : ∀ L : V → Bool, ∑ i ∈ pairs, w i * sep L (x i) (y i) ≤ M) :
    (∑ i ∈ pairs, w i * (G.dist (x i) (y i) : ℝ)) ≤
      a * (∑ i ∈ pairs, w i) + b*M := by
  obtain ⟨P,hp,hd⟩ := H.normalize
  exact weighted pairs Finset.univ x y w (fun i => G.dist (x i) (y i))
    P.bit P.w a b M hw (fun i _ => P.pos i) hp (Nat.cast_nonneg _) cut
    (fun i _ => hd (x i) (Set.mem_univ _) (y i) (Set.mem_univ _))

theorem weighted_terminal_bound [Finite V] [Nontrivial V] (conn : G.Connected)
    {I : Type v} (pairs : Finset I) (x y : I → V) (w : I → ℝ)
    (hw : ∀ i ∈ pairs, 0 ≤ w i) {M : ℝ}
    (cut : ∀ L : V → Bool, ∑ i ∈ pairs, w i * sep L (x i) (y i) ≤ M) :
    (∑ i ∈ pairs, w i * (G.dist (x i) (y i) : ℝ)) ≤
      3 * (∑ i ∈ pairs, w i) + 3*((coverMin G-1 : ℕ) : ℝ)*M ∧
    (∑ i ∈ pairs, w i * (G.dist (x i) (y i) : ℝ)) ≤
      3 * (∑ i ∈ pairs, w i) + 3*((bipartiteOrder G-G.indepNum-1 : ℕ) : ℝ)*M := by
  constructor
  · simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      (simultaneous conn).at_min.linear pairs x y w hw cut
  · simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      (simultaneous conn).at_gap.linear pairs x y w hw cut
/-- Terminal-specific endpoint correction for any prescribed cover. -/
theorem corrected [Finite V] [Nontrivial V] (conn : G.Connected)
    (hc : G.IsVertexCover C) [DecidablePred (· ∈ C)] :
    ∃ P : Mix V, P.mass = 1 ∧ ∀ x y, (G.dist x y : ℝ) ≤
      3 - (if x ∈ C then 1 else 0) - (if y ∈ C then 1 else 0) +
       3*(((G.induce C).indepNum-1 : ℕ) : ℝ)*P.val x y := by
  obtain ⟨f,fc,ff,fd,_⟩ := retract conn hc
  obtain ⟨P,hm,hu⟩ := (on_cover conn C hc (G.induce C).indepNum
    (fun _ sc ii => card_le_induced sc ii)).normalize
  refine ⟨P.pull f,hm,?_⟩
  intro x y
  have dx (z : V) : (G.dist z (f z):ℝ) ≤ 1 - (if z ∈ C then 1 else 0) := by
    by_cases hz : z ∈ C
    · simp [hz,ff z hz]
    simpa [hz] using fd z
  have tri : (G.dist x y:ℝ) ≤ (G.dist x (f x):ℝ) + G.dist (f x) (f y) + G.dist y (f y) := by
    have H := conn.dist_triangle (u:=x) (v:=f x) (w:=f y)
    have H' := conn.dist_triangle (u:=x) (v:=f y) (w:=y)
    rw [G.dist_comm (u:=f y) (v:=y)] at H'
    exact_mod_cast (show G.dist x y ≤ G.dist x (f x)+G.dist (f x) (f y)+G.dist y (f y) by omega)
  rw [Mix.pull_val]
  have z := hu (f x) (fc x) (f y) (fc y)
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at z
  linarith [dx x, dx y]

#print axioms corrected
#print axioms simultaneous
#print axioms random_cut
#print axioms terminal_bound
#print axioms weighted_terminal_bound
end
end Terminals
