import Tree

/-! One compatible cut for the unique short pair of centres.
    The random pair law controls the summed cost. For the pointwise bound
    a deterministic painting works regardless of its choice on common neighbours. -/
namespace Terminals.Tree
open SimpleGraph TerminalLaw Finset Stability STBudget Centers
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
universe u
variable {V : Type u} {G : SimpleGraph V} {J : Finset V} {C : Set V} {a b : V}

/-- The specific random law used by Terminals.pair_start, before forgetting
    the identity of its support. -/
private theorem pair_law [Fintype V] [DecidableEq V] (conn : G.Connected)
    (sub : (↑J : Set V) ⊆ C) (free : G.IsIndepSet J) (hmax : MaxC G C J)
    (ab : a ≠ b) (ha : a ∈ J) (hb : b ∈ J) (dist : G.dist a b ≤ 2)
    (solo : Singly G J {a,b}) :
    ∀ x ∈ bags G C {a,b}, ∀ y ∈ bags G C {a,b}, (G.dist x y : ℝ) ≤
     1+(Mix.random (paintPair G a b) 3).val x y := by
  let f := paintPair G a b
  let P := Mix.random f 3
  have close {x y i : V} (hx : G.dist i x ≤ 1) (hy : G.dist i y ≤ 1) :
      G.dist x y ≤ 2 := by
    have t := conn.dist_triangle (u:=x) (v:=i) (w:=y)
    rw [G.dist_comm (u:=x) (v:=i)] at t
    omega
  have cross {x y : V} (hx : G.dist a x ≤ 1) (hy : G.dist b y ≤ 1) :
      G.dist x y ≤ 4 := by
    have t := conn.dist_triangle (u:=x) (v:=a) (w:=b)
    have u := conn.dist_triangle (u:=x) (v:=b) (w:=y)
    rw [G.dist_comm (u:=x) (v:=a)] at t
    omega
  have random_bound {x y : V} (free : f x = none) (d : G.dist x y ≤ 2) :
      (G.dist x y : ℝ) ≤ (1 : ℝ) + P.val x y := by
    by_cases e : x=y
    · subst y
      simpa using add_nonneg (show (0:ℝ) ≤ 1 by norm_num) (P.nonneg x x)
    have u : P.val x y + P.val x y = ↑(3:ℕ) := Mix.half_val f 3 free e
    have v : (G.dist x y:ℝ) ≤ 2 := by exact_mod_cast d
    norm_num at u
    linarith
  have fixed_bound {x y : V} (fx : f x = some false) (fy : f y = some true)
      (dx : G.dist a x ≤ 1) (dy : G.dist b y ≤ 1) :
      (G.dist x y : ℝ) ≤ (1:ℝ)+P.val x y := by
    have e : P.val x y = ↑(3:ℕ) := Mix.fixed_val f 3 fx fy (by decide)
    have u : (G.dist x y : ℝ) ≤ 4 := by exact_mod_cast cross dx dy
    rw [e]
    norm_num
    exact_mod_cast u
  intro x hx y hy
  change (G.dist x y : ℝ) ≤ 1 + P.val x y
  rcases pair_color conn ab ha hb solo hx with ⟨fx,px⟩|⟨fx,px⟩|⟨fx,ax,bx⟩ <;>
    rcases pair_color conn ab ha hb solo hy with ⟨fy,py⟩|⟨fy,py⟩|⟨fy,ay,byy⟩
  · apply le_trans _ (le_add_of_nonneg_right (P.nonneg x y))
    exact_mod_cast private_clique conn sub free hmax ha hx.1 hy.1 px.1 py.1 px.2 py.2
  · exact fixed_bound fx fy px.1 py.1
  · rw [G.dist_comm, P.symm]; exact random_bound fy (close ay px.1)
  · rw [G.dist_comm, P.symm]; exact fixed_bound fy fx py.1 px.1
  · apply le_trans _ (le_add_of_nonneg_right (P.nonneg x y))
    exact_mod_cast private_clique conn sub free hmax hb hx.1 hy.1 px.1 py.1 px.2 py.2
  · rw [G.dist_comm, P.symm]; exact random_bound fy (close byy px.1)
  · exact random_bound fx (close ax py.1)
  · exact random_bound fx (close bx py.1)
  · exact random_bound fx (close ax ay)

/-- Send a common neighbour to either of its two centres. -/
private theorem right_centre [DecidableEq V] (conn : G.Connected)
    (ab : a ≠ b) (ha : a ∈ J) (hb : b ∈ J)
    (solo : Singly G J {a,b}) (v : V → Bool) {x : V} (hx : x ∈ bags G C {a,b}) :
    G.dist (if Mix.paint (paintPair G a b) v x then b else a) x ≤ 1 := by
  rcases pair_color conn ab ha hb solo hx with ⟨fx,px⟩|⟨fx,px⟩|⟨fx,ax,bx⟩
  · simpa only [Mix.paint,fx,Option.getD_some,Bool.false_eq_true,↓reduceIte] using px.1
  · simpa only [Mix.paint,fx,Option.getD_some,↓reduceIte] using px.1
  · simp only [Mix.paint,fx,Option.getD_none]
    split <;> assumption

theorem pair_start [Fintype V] [DecidableEq V] (conn : G.Connected)
    (sub : (↑J : Set V) ⊆ C) (free : G.IsIndepSet J) (hmax : MaxC G C J)
    (ab : a ≠ b) (ha : a ∈ J) (hb : b ∈ J) (dist : G.dist a b ≤ 2)
    (solo : Singly G J {a,b}) :
    Cert G (bags G C {a,b}) 1 2 3 1 := by
  intro S p hp
  let f := paintPair G a b
  let P := Mix.random f 3
  let F (v : V → Bool) (x : V) := Mix.paint f v (p x)
  obtain ⟨v,_,best⟩ := Finset.exists_max_image (Finset.univ : Finset (V → Bool))
    (fun u => cutscore S (F u)) Finset.univ_nonempty
  have avg : (∑ i ∈ S.offDiag, P.val (p i.1) (p i.2)) ≤ 3 * cutscore S (F v) := by
    unfold Mix.val
    rw [sum_comm]
    calc
      _ ≤ ∑ j : P.Ω, P.w j * cutscore S (F v) := by
        apply Finset.sum_le_sum
        intro j _
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (P.pos j)
        exact best j (Finset.mem_univ _)
      _ = _ := by
        rw [← sum_mul]
        have e : P.mass=3 := by simp [P]
        rw [← e]
        rfl
  have unit : total 1 G S p ≤ (S.offDiag.card:ℝ) + 3 * cutscore S (F v) := by
    calc
      _ ≤ ∑ i ∈ S.offDiag, (1+P.val (p i.1) (p i.2)) := by
        refine sum_le_sum fun i _ => ?_
        rw [Nat.cast_one]
        exact max_le (le_add_of_nonneg_right (P.nonneg _ _))
          (pair_law conn sub free hmax ab ha hb dist solo _ (hp _) _ (hp _))
      _ ≤ _ := by
        rw [sum_add_distrib, sum_const,nsmul_eq_mul,mul_one]
        exact add_le_add le_rfl avg
  refine ⟨[F v],rfl,?_,?_,?_,?_⟩
  · intro j hj l hl
    have e : j = F v := List.mem_singleton.mp hj
    have d : l = F v := List.mem_singleton.mp hl
    subst j l
    exact ⟨false,false,fun _ _ h => h⟩
  · intro j hj x y eq
    rw [List.mem_singleton.mp hj]
    unfold F
    rw [eq]
  · intro x y
    let A (i : V) := if F v i then b else a
    have near (i : V) : G.dist (A i) (p i) ≤ 1 :=
      right_centre conn ab ha hb solo v (hp i)
    have span : (G.dist (A x) (A y):ℝ) ≤ 3*sep (F v) x y := by
      have flip : G.dist b a ≤ 2 := by rw [G.dist_comm]; exact dist
      cases ex : F v x <;> cases ey : F v y <;> simp [A, sep,ex,ey] <;> omega
    have hx := near x
    have hy := near y
    have tr := conn.dist_triangle (u:=p x) (v:=A x) (w:=A y)
    have tr' := conn.dist_triangle (u:=p x) (v:=A y) (w:=p y)
    rw [G.dist_comm (u:=A x) (v:=p x)] at hx
    have dd : (G.dist (p x) (p y):ℝ) ≤ 2 + G.dist (A x) (A y) :=
      by exact_mod_cast (show G.dist (p x) (p y) ≤ 2 + G.dist (A x) (A y) by omega)
    simp only [Nat.cast_ofNat,steps,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    exact dd.trans (add_le_add le_rfl span)
  · have hbnd : cutscore S (F v) ≤ 2 * K S.card := sep_offDiag_le S (F v)
    simp only [Nat.cast_ofNat,Nat.cast_one,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    linarith only [unit,hbnd]

#print axioms pair_start
end
end Terminals.Tree
