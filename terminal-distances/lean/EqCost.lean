import EqBase
import BudgetSupport

namespace Terminals.Tight
open SimpleGraph TerminalLaw Finset Stability
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
universe u v
variable {V : Type u} {G : SimpleGraph V} {I : Type v}

theorem mass_cost (pairs : Finset I) (x y : I → V) (w : I → ℝ) (M : ℝ)
    (bound : ∀ L : V → Bool, ∑ i ∈ pairs, w i * sep L (x i) (y i) ≤ M)
    (P : Mix V) : (∑ i ∈ pairs, w i * P.val (x i) (y i)) ≤ P.mass * M := by
  unfold Mix.val Mix.mass
  simp only [mul_sum]
  rw [sum_comm, sum_mul]
  apply sum_le_sum
  intro j _
  apply le_trans _ (mul_le_mul_of_nonneg_left (bound (P.bit j)) (P.pos j))
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun i _ => by ring)

theorem nohalf (k n : ℕ) (e : (k:ℝ)=3+(n+3/2:ℝ)) : False := by
  have t : 2*k=9+2*n := by
    exact_mod_cast (show 2*(k:ℝ)=9+2*(n:ℝ) by linarith)
  omega

def OptimalList (G : SimpleGraph V) (pairs : Finset I) (x y : I → V) (w : I → ℝ) (M : ℝ)
    (L : List (V → Bool)) :=
  (∀ i ∈ pairs, 0 < w i → (G.dist (x i) (y i):ℝ)=3+3*steps L (x i) (y i)) ∧
  ∀ c ∈ L, (∑ i ∈ pairs, w i * sep c (x i) (y i)) = M

theorem cost_iff (pairs : Finset I) (x y : I → V) (w : I → ℝ) (M : ℝ)
    (_hw : ∀ i ∈ pairs, 0 ≤ w i)
    (bound : ∀ c : V → Bool, ∑ i ∈ pairs, w i * sep c (x i) (y i) ≤ M)
    (L : List (V → Bool)) :
    (∑ i ∈ pairs, w i * steps L (x i) (y i)) ≤ L.length * M ∧
    ((∑ i ∈ pairs, w i * steps L (x i) (y i)) = L.length * M ↔
      ∀ c ∈ L, (∑ i ∈ pairs, w i * sep c (x i) (y i)) = M) := by
  induction L with
  | nil => simp [steps]
  | cons c L ih =>
    have e (i : I) : steps (c::L) (x i) (y i) = sep c (x i) (y i) + steps L (x i) (y i) := rfl
    simp only [e,mul_add,sum_add_distrib,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      List.forall_mem_cons]
    have a := bound c
    have b := ih.1
    rw [← ih.2]
    constructor
    · linarith
    constructor
    · intro q;constructor <;> linarith
    · rintro ⟨z,t⟩;linarith

theorem value (pairs : Finset I) (x y : I → V) (w : I → ℝ)
    (hw : ∀ i ∈ pairs, 0 ≤ w i)
    (L : List (V → Bool))
    (tight : ∀ i ∈ pairs, 0 < w i → (G.dist (x i) (y i):ℝ)=3+3*steps L (x i) (y i)) :
    (∑ i ∈ pairs, w i * (G.dist (x i) (y i) : ℝ)) =
    3*(∑ i ∈ pairs, w i)+3*(∑ i ∈ pairs, w i * steps L (x i) (y i)) := by
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rcases (hw i hi).eq_or_lt with z|p
  · rw [←z];ring
  rw [tight i hi p];ring

theorem necessity {C : Set V} {l : ℕ} (conn : G.Connected) (hc : G.IsVertexCover C)
    [Fintype V] [Nontrivial V] (record : Record G C l)
    (pairs : Finset I) (x y : I → V) (w : I → ℝ) (M : ℝ)
    (hw : ∀ i ∈ pairs, 0 ≤ w i)
    (bound : ∀ c : V → Bool, ∑ i ∈ pairs, w i * sep c (x i) (y i) ≤ M)
    (eq : (∑ i ∈ pairs, w i * (G.dist (x i) (y i) : ℝ)) = 3*(∑ i ∈ pairs, w i)+3*(l:ℝ)*M) :
    ∃ L, List.length L = l ∧ laminar univ L ∧ OptimalList G pairs x y w M L := by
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
  have cost := mass_cost pairs x y w M bound P
  rw [mass] at cost
  have tight : ∀ i ∈ pairs, 0 < w i → (G.dist (x i) (y i):ℝ)=3+3*steps L (x i) (y i) := by
    intro i hi pos
    have E : (G.dist (x i) (y i):ℝ)=3+P.val (x i) (y i) := by
      refine (up _ _).eq_or_lt.resolve_right fun lt => ?_
      have bad : (∑ j ∈ pairs, w j * (G.dist (x j) (y j):ℝ)) <
          (∑ j ∈ pairs, (3*w j+ w j*P.val (x j) (y j))) := by
        apply sum_lt_sum
        · intro j hj
          linarith only [mul_le_mul_of_nonneg_left (up (x j) (y j)) (hw j hj)]
        · exact ⟨i,hi,by linarith only [mul_lt_mul_of_pos_left lt pos]⟩
      rw [sum_add_distrib,←mul_sum] at bad
      linarith only [bad,cost,eq]
    rcases (dom (x i) (y i)).2 with h|⟨n,h⟩
    · rwa [h] at E
    rw [h] at E
    exact (nohalf _ _ E).elim
  refine ⟨L,hl,lam,tight,(cost_iff pairs x y w M hw bound L).2.mp ?_⟩
  rw [hl]
  linarith only [eq,value pairs x y w hw L tight]

#print axioms necessity
end
end Terminals.Tight
