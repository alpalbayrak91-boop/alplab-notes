import LeafCost
/-! Save both leaf charges simultaneously for a terminal attached to a
  and a terminal which can use either a or b. -/
namespace Centers
open SimpleGraph TerminalLaw Terminals Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S T U : Finset V}

lemma cut_price (p : V → V) (a : V) (S : Finset V) :
    let n := (S.filter fun x => p x=a).card
    (∑ e ∈ S.offDiag, sep (fun x => decide (p x=a)) e.1 e.2) = 2*n*((S.card:ℝ)-n) := by
  let c := fun x => decide (p x=a)
  have e : ((S.filter (fun x => ¬c x=true)).card : ℝ) =
      S.card - ((S.filter (fun x => c x=true)).card:ℝ) := by
    rw [eq_sub_iff_add_eq,add_comm]
    exact_mod_cast card_filter_add_card_filter_not (s:=S) (fun x => c x=true)
  rw [sum_offDiag_eq S (sep c) (by intro x;simp [sep]),sep_sum_eq,e]
  simp [c]

def rebate (p : V → V) (a : V) (U : Finset V) (x y : V) : ℝ :=
  (if p x=a then 1 else 0)*(if y ∈ U then 1 else 0)

lemma rebate_sum (p : V → V) (a : V) (us : U ⊆ S) (na : ∀ x ∈ U, p x ≠ a) :
    (∑ e ∈ S.offDiag, (rebate p a U e.1 e.2 + rebate p a U e.2 e.1)) =
    2*((S.filter fun x => p x=a).card:ℝ)*U.card := by
  have zero (x : V) : rebate p a U x x = 0 := by
    by_cases h : x ∈ U
    · simp [rebate,na x h]
    simp [rebate,h]
  rw [sum_offDiag_eq S (fun x y => rebate p a U x y + rebate p a U y x) (by simp [zero])]
  simp only [sum_add_distrib]
  rw [sum_comm (f:=fun x y => rebate p a U y x)]
  have k : S ∩ U=U := inter_eq_right.mpr us
  unfold rebate
  simp only [← mul_sum, ← sum_mul]
  simp [k]
  ring

lemma double_cost (conn : G.Connected) {m : ℕ} (p : V → V) {a b : V} (ab : a ≠ b)
    (ts : T ⊆ S) (ut : U ⊆ T)
    (rad : ∀ x ∈ S, G.dist x (p x) ≤ 1 + if x ∈ T then 1 else 0)
    (extra : ∀ x ∈ U, p x=b ∧ G.dist x a ≤ 2)
    (P : Mix V) (mass : P.mass = 3*m)
    (cost : ∀ x y, (G.dist (p x) (p y):ℝ) ≤ P.val x y +
        3*sep (fun t => decide (p t=a)) x y + 3*sep (fun t => decide (p t=b)) x y) :
    let c := (S.filter fun x => p x=a).card
    let d := (S.filter fun x => p x=b).card
    (∑ x ∈ S, ∑ y ∈ S, (G.dist x y:ℝ)) ≤
      2*((S.card:ℝ)*(S.card-1)) + 2*T.card*((S.card:ℝ)-1) +
        3*(m:ℝ)*(2*((S.card^2/4:ℕ):ℝ)) +
        6*(c*((S.card:ℝ)-c) + d*((S.card:ℝ)-d) - 2*c*U.card) := by
  let r (x : V) : ℝ := 1 + if x ∈ T then 1 else 0
  have rs : (∑ x ∈ S, r x) = S.card + (T.card:ℝ) := by
    have e : S ∩ T = T := inter_eq_right.mpr ts
    simp [r,sum_add_distrib,e]
  have rd (x : V) (hx : x ∈ S) : (G.dist x (p x):ℝ) ≤ r x := by
    have h := rad x hx
    by_cases t : x ∈ T <;> simp only [r,t,ite_true,ite_false] at h ⊢ <;> exact_mod_cast h
  have low {x y : V} (hx : x ∈ S) (e : p x=a) (hy : y ∈ U) :
      (G.dist x y:ℝ) ≤ r x + r y := by
    have h := rd x hx
    rw [e] at h
    have d : (G.dist x y:ℝ) ≤ (G.dist x a:ℝ) + 2 := by
      have u := (extra y hy).2
      rw [G.dist_comm] at u
      exact_mod_cast (conn.dist_triangle (v:=a) (u:=x) (w:=y)).trans (Nat.add_le_add_left u _)
    have rh : r y = 2 := by simp [r,ut hy];norm_num
    linarith
  have na (x : V) (hx : x ∈ U) : p x ≠ a := by rw [(extra x hx).1];exact ab.symm
  let f (z x : V) := decide (p x=z)
  have H : (∑ e ∈ S.offDiag, ((G.dist e.1 e.2:ℝ)+
        6*(rebate p a U e.1 e.2 + rebate p a U e.2 e.1))) ≤
      ∑ e ∈ S.offDiag, ((r e.1+r e.2)+P.val e.1 e.2+3*sep (f a) e.1 e.2+3*sep (f b) e.1 e.2) := by
    apply sum_le_sum
    intro e he
    obtain ⟨x,y,_⟩ := mem_offDiag.mp he
    have pp := P.nonneg e.1 e.2
    by_cases u : p e.1=a ∧ e.2 ∈ U
    · have h := low x u.1 u.2
      simp [sep,rebate,f,u.1,u.2,(extra _ u.2).1,ab,Ne.symm ab]
      linarith
    by_cases v : p e.2=a ∧ e.1 ∈ U
    · have h := low y v.1 v.2
      rw [G.dist_comm] at h
      simp [sep,rebate,f,v.1,v.2,(extra _ v.2).1,ab,Ne.symm ab]
      linarith
    have zero {i j : V} (h : ¬(p i=a ∧ j ∈ U)) : rebate p a U i j = 0 := by
      by_cases q : p i=a
      · simp [rebate,show j ∉ U from fun t => h ⟨q,t⟩]
      simp [rebate,q]
    rw [zero u,zero v]
    have t : (G.dist e.1 e.2:ℝ) ≤ (G.dist e.1 (p e.1):ℝ) +
        G.dist e.2 (p e.2) + G.dist (p e.1) (p e.2) := by
      have t1 := conn.dist_triangle (u:=e.1) (v:=p e.1) (w:=e.2)
      have t2 := conn.dist_triangle (u:=p e.1) (v:=p e.2) (w:=e.2)
      rw [G.dist_comm (u:=p e.2) (v:=e.2)] at t2
      exact_mod_cast (show G.dist e.1 e.2 ≤ G.dist e.1 (p e.1) +
        G.dist e.2 (p e.2) + G.dist (p e.1) (p e.2) by omega)
    unfold f
    linarith only [t,rd _ x,rd _ y,cost e.1 e.2]
  unfold f at H
  rw [sum_add_distrib,sum_offDiag_eq S (fun x y => (G.dist x y:ℝ)) (by simp),
    ←mul_sum,rebate_sum p a (Subset.trans ut ts) na,sum_add_distrib,sum_add_distrib,
    sum_add_distrib,mark_count,rs,←mul_sum,←mul_sum,cut_price,cut_price] at H
  have pe := P.sum_offDiag_le S
  rw [mass] at pe
  dsimp at H ⊢
  linarith only [H,pe]
#print axioms double_cost
end
end Centers
