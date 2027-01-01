import EqSpare
import CentersAverage
import CentersTransfer
import Main

namespace Centers
open SimpleGraph TerminalLaw Terminals Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S T J : Finset V}

lemma mark_count (S : Finset V) (r : V → ℝ) :
    (∑ e ∈ S.offDiag, (r e.1 + r e.2)) = 2*((S.card:ℝ)-1)*(∑ x ∈ S, r x) := by
  have E := sum_product' S S (fun x y => r x + r y)
  rw [← S.diag_union_offDiag, sum_union S.disjoint_diag_offDiag,sum_diag] at E
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum] at E
  rw [sum_add_distrib]
  linarith

lemma pay (conn : G.Connected) {b : ℕ} (p : V → V) (cut : V → Bool)
    (ts : T ⊆ S)
    (rad : ∀ x ∈ S, G.dist x (p x) ≤ 1 + if x ∈ T then 1 else 0)
    (P : Mix V) (mass : P.mass = 3*b)
    (cost : ∀ x y, (G.dist (p x) (p y):ℝ) ≤ P.val x y + 3*sep cut x y) :
    let c := (S.filter fun x => cut x=true).card
    (∑ x ∈ S, ∑ y ∈ S, (G.dist x y:ℝ)) ≤
      2*((S.card:ℝ)*(S.card-1)) + 2*T.card*((S.card:ℝ)-1) +
        3*(b:ℝ)*(2*((S.card^2/4:ℕ):ℝ)) + 6*c*((S.card:ℝ)-c) := by
  let r (x : V) : ℝ := 1 + if x ∈ T then 1 else 0
  have rs : (∑ x ∈ S, r x) = S.card + (T.card:ℝ) := by
    have e : S ∩ T = T := inter_eq_right.mpr ts
    simp [r,sum_add_distrib,e]
  have rd (x : V) (hx : x ∈ S) : (G.dist x (p x):ℝ) ≤ r x := by
    have h := rad x hx
    by_cases t : x ∈ T <;> simp only [r,t,ite_true,ite_false] at h ⊢ <;> exact_mod_cast h
  have H : (∑ e ∈ S.offDiag, (G.dist e.1 e.2:ℝ)) ≤
      ∑ e ∈ S.offDiag, ((r e.1+r e.2) + P.val e.1 e.2 + 3*sep cut e.1 e.2) := by
    apply sum_le_sum
    intro e he
    obtain ⟨x,y,_⟩ := mem_offDiag.mp he
    have t : (G.dist e.1 e.2:ℝ) ≤ (G.dist e.1 (p e.1):ℝ) +
        G.dist e.2 (p e.2) + G.dist (p e.1) (p e.2) := by
      have t1 := conn.dist_triangle (u:=e.1) (v:=p e.1) (w:=e.2)
      have t2 := conn.dist_triangle (u:=p e.1) (v:=p e.2) (w:=e.2)
      rw [G.dist_comm (u:=p e.2) (v:=e.2)] at t2
      exact_mod_cast (show G.dist e.1 e.2 ≤ G.dist e.1 (p e.1) +
        G.dist e.2 (p e.2) + G.dist (p e.1) (p e.2) by omega)
    linarith only [t,rd _ x,rd _ y,cost e.1 e.2]
  rw [sum_offDiag_eq S (fun x y => (G.dist x y:ℝ)) (by simp),sum_add_distrib,
    sum_add_distrib,mark_count,rs,←mul_sum,sum_offDiag_eq S (sep cut) (by intro x;simp [sep]),
    sep_sum_eq] at H
  have pe := P.sum_offDiag_le S
  rw [mass] at pe
  have e : ((S.filter (fun x => ¬cut x=true)).card : ℝ) =
      S.card - ((S.filter (fun x => cut x=true)).card:ℝ) := by
    rw [eq_sub_iff_add_eq,add_comm]
    exact_mod_cast card_filter_add_card_filter_not (s:=S) (fun x => cut x=true)
  rw [e] at H
  dsimp
  linarith only [H,pe]

omit [DecidableEq V] in
lemma bare (conn : G.Connected) (L : Linked G J) (ne : J.Nonempty)
    {m : ℕ} (sz : J.card ≤ m) (p : V → V) (hp : ∀ x, p x ∈ J) :
    ∃ P : Mix V, P.mass = 3*((m-1:ℕ):ℝ) ∧
      ∀ x y, (G.dist (p x) (p y):ℝ) ≤ P.val x y := by
  obtain ⟨P,e,up⟩ := (Tight.spare_card conn L ne).pad (k:=3*(m-1)) (by omega)
  refine ⟨P.pull p,by simp [e],?_⟩
  intro x y
  simpa using up (p x) (hp x) (p y) (hp y)

lemma last (conn : G.Connected) (L : Linked G J) {z : V} (hz : z ∈ J)
    (rest : Linked G (J.erase z)) {m : ℕ} (sz : J.card = m+1) (pm : 1 ≤ m)
    (p : V → V) (hp : ∀ x, p x ∈ J) :
    ∃ P : Mix V, P.mass = 3*((m-1:ℕ):ℝ) ∧
      ∀ x y, (G.dist (p x) (p y):ℝ) ≤ P.val x y + 3*sep (fun t => decide (p t=z)) x y := by
  have n : (J.erase z).card = m := by rw [card_erase_of_mem hz,sz];omega
  have ne : (J.erase z).Nonempty := card_pos.mp (by omega)
  obtain ⟨a,ha,w,hw,nw,d⟩ := L (J.erase z) (erase_subset _ _) ne
    (by intro e;rw [e] at n;omega)
  have we : w=z := Classical.byContradiction fun h => nw (mem_erase.mpr ⟨h,hw⟩)
  subst w
  let f (x : V) := if p x = z then a else p x
  have hf (x : V) : f x ∈ J.erase z := by
    unfold f;split
    · exact ha
    · exact mem_erase.mpr ⟨by assumption,hp x⟩
  obtain ⟨P,mass,dist⟩ := bare conn rest ne n.le f hf
  refine ⟨P,mass,?_⟩
  intro x y
  have tri (x : V) : (G.dist (p x) z : ℝ) ≤ G.dist (p x) a + (3:ℝ) := by
    exact_mod_cast (conn.dist_triangle (v:=a) (u:=p x) (w:=z)).trans (Nat.add_le_add_left d _)
  have v := dist x y
  by_cases hx : p x=z <;> by_cases hy : p y=z <;> simp [hx,hy,sep,f] at v ⊢
  · exact P.nonneg _ _
  · rw [G.dist_comm (u:=z)]; rw [G.dist_comm (u:=a)] at v
    linarith [tri y]
  · linarith [tri x]
  · exact v

end
end Centers
