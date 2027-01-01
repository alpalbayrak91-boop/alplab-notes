import TreeMain
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Sharpness of the uniform stability exponent.

Use a balanced family in the existing Sharp.graph, replacing one left
terminal by an interior bridge. This costs at most 3r+3m in the deficit
for 2m terminals. Any full bipartition must put this terminal together
with an endpoint terminal, at distance at least 3(r+1).
-/
namespace Terminals.Stability
open SimpleGraph TerminalLaw Finset Centers
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical
universe u

variable {V : Type u} {X : Type}

theorem insert_dist [DecidableEq V] (G : SimpleGraph V) (S : Finset V) {z : V} (hz : z ∉ S) :
    (∑ x ∈ insert z S, ∑ y ∈ insert z S, (G.dist x y:ℝ)) =
    (∑ x ∈ S, ∑ y ∈ S, (G.dist x y:ℝ)) + 2*(∑ y ∈ S, (G.dist z y:ℝ)) := by
  rw [sum_insert hz]
  simp_rw [sum_insert hz]
  have rev : (∑ x ∈ S, (G.dist x z:ℝ)) = ∑ x ∈ S, (G.dist z x:ℝ) :=
    sum_congr rfl fun x _ => by rw [G.dist_comm]
  rw [G.dist_self, Nat.cast_zero,sum_add_distrib,rev]
  ring

theorem swap_dist [DecidableEq V] (G : SimpleGraph V) (S : Finset V) {z u : V}
    (hz : z ∉ S) (hu : u ∉ S) (h : ℕ) :
    deficit G (insert u S) h = deficit G (insert z S) h +
      ∑ y ∈ S, ((G.dist z y:ℝ) - G.dist u y) := by
  unfold deficit
  rw [card_insert_of_notMem hz,card_insert_of_notMem hu,insert_dist G S hz,insert_dist G S hu,
    sum_sub_distrib]
  ring

theorem balanced_zero {m : ℕ} (T : Finset X) (cut : X → Bool)
    (half : (T.filter (fun x => cut x = true)).card = m) (full : T.card = 2*m)
    (n : ℕ) :
    deficit (Sharp.graph n cut) (T.map ⟨Sharp.leaf n, Sharp.leaf_injective n⟩) (n+1)=0 := by
  let G := Sharp.graph n cut
  let e : X ↪ Sharp.Node n X := ⟨Sharp.leaf n, Sharp.leaf_injective n⟩
  have term : (∑ x ∈ T, ∑ y ∈ T, (G.dist (e x) (e y):ℝ)) =
      3 * (T.offDiag.card:ℝ) + 3*n*(2*K T.card) := by
    have sepK : (∑ p ∈ T.offDiag, sep cut p.1 p.2) = 2*K T.card := by
      rw [sum_offDiag_eq T (sep cut) (by intro x; simp [sep]),sep_sum_eq,K_formula]
      have ht := card_filter_add_card_filter_not (s:=T) (fun x => cut x = true)
      rw [half,full] at ht
      have hh : (T.filter (fun x => ¬cut x = true)).card = m := by omega
      rw [half,hh,full,show 2*m/2=m by omega,Nat.cast_mul,Nat.cast_ofNat]
      ring
    rw [← sum_offDiag_eq T (fun x y => (G.dist (e x) (e y):ℝ)) (by simp)]
    calc
      _ = ∑ p ∈ T.offDiag, (3+3*(n:ℝ)*sep cut p.1 p.2) := by
        apply sum_congr rfl
        intro p hp
        change ((Sharp.graph n cut).dist (Sharp.leaf n p.1) (Sharp.leaf n p.2):ℝ) = _
        rw [Sharp.distance_exact n cut p.1 p.2 (mem_offDiag.mp hp).2.2]
        unfold sep
        split <;> push_cast <;> simp
      _ = _ := by
        rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,sepK]
        ring
  change deficit G (T.map e) (n+1) = 0
  unfold deficit W
  simp only [card_map,sum_map]
  rw [term,card_offDiag_real,Nat.cast_add,Nat.cast_one]
  ring

/-- The extra marked vertex is the bridge immediately after row r. -/
def bridge {n : ℕ} (X : Type) (r : Sharp.Row n) : Sharp.Node n X := .inr (.inl r)

theorem bridge_far {n : ℕ} (r : Sharp.Row n) (hr : 2*r.val+1 ≤ n)
    (cut : X → Bool) (x : X) :
    3*(r.val+1) ≤ (Sharp.graph n cut).dist (bridge X r) (Sharp.leaf n x) := by
  have a := Sharp.dist_level cut (bridge X r) (Sharp.leaf n x)
  have b := Sharp.dist_level cut (Sharp.leaf n x) (bridge X r)
  rw [SimpleGraph.dist_comm] at b
  cases h : cut x <;> simp [Sharp.level,bridge,Sharp.leaf,h] at a b ⊢ <;> omega

theorem bridge_loss {n : ℕ} (r : Sharp.Row n)
    (cut : X → Bool) {z x : X} (hz : cut z = false) (ne : x ≠ z) :
    let G := Sharp.graph n cut
    (G.dist (Sharp.leaf n z) (Sharp.leaf n x):ℝ) - G.dist (bridge X r) (Sharp.leaf n x) ≤
      if cut x then 3*(r.val:ℝ)+3 else -3*(r.val:ℝ) := by
  intro G
  have a := Sharp.dist_level cut (bridge X r) (Sharp.leaf n x)
  have b := Sharp.dist_level cut (Sharp.leaf n x) (bridge X r)
  rw [SimpleGraph.dist_comm] at b
  change ((Sharp.graph n cut).dist (Sharp.leaf n z) (Sharp.leaf n x):ℝ) - _ ≤ _
  rw [Sharp.distance_exact n cut z x ne.symm,hz]
  cases h : cut x
  · have u : 3*r.val+3 ≤ (Sharp.graph n cut).dist (bridge X r) (Sharp.leaf n x) := by
      simpa [Sharp.level,bridge,Sharp.leaf,h] using b
    have t : 3*(r.val:ℝ)+3 ≤ (G.dist (bridge X r) (Sharp.leaf n x):ℝ) := by exact_mod_cast u
    simp only [Bool.false_eq_true,ite_true,ite_false,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
      Nat.cast_zero]
    linarith
  · have u : 3*(n+1) ≤ (3*r.val+3) + (Sharp.graph n cut).dist (bridge X r) (Sharp.leaf n x) := by
      simpa [Sharp.level,bridge,Sharp.leaf,h] using a
    have t : 3*((n:ℝ)+1) ≤ 3*(r.val:ℝ)+3+(G.dist (bridge X r) (Sharp.leaf n x):ℝ) := by
      exact_mod_cast u
    simp only [Bool.false_eq_true,ite_true,ite_false,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
      Nat.cast_one]
    linarith

theorem bridge_total [DecidableEq X] {n m : ℕ} (T : Finset X) (cut : X → Bool) (z : X)
    (hz : z ∈ T) (side : cut z = false)
    (half : (T.filter (fun x => cut x = true)).card = m) (full : T.card = 2*m)
    (r : Sharp.Row n) :
    let G := Sharp.graph n cut
    let e : X ↪ Sharp.Node n X := ⟨Sharp.leaf n, Sharp.leaf_injective n⟩
    deficit G (insert (bridge X r) ((T.erase z).map e)) (n+1) ≤ 3*(r.val:ℝ)+3*m := by
  intro G e
  have ez : e z ∉ (T.erase z).map e := by simp
  have eb : bridge X r ∉ (T.erase z).map e := by
    intro he
    obtain ⟨x,_,h⟩ := mem_map.mp he
    exact Sum.inl_ne_inr (Sum.inr.inj h.symm)
  have old : insert (e z) ((T.erase z).map e) = T.map e := by
    rw [← map_insert,insert_erase hz]
  rw [swap_dist G _ ez eb,old]
  have z0 : deficit G (T.map e) (n+1)=0 := balanced_zero T cut half full n
  let c (x : X) : ℝ := if cut x then 3*(r.val:ℝ)+3 else -3*(r.val:ℝ)
  have su : ∑ x ∈ T, c x = 3*(m:ℝ) := by
    have eq := card_filter_add_card_filter_not (s:=T) (fun x => cut x = true)
    rw [full,half] at eq
    have hh : (T.filter (fun x => ¬cut x = true)).card = m := by omega
    unfold c
    rw [sum_ite,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,half,hh]
    ring
  rw [z0,zero_add,sum_map]
  calc
    _ ≤ ∑ x ∈ T.erase z, c x := by
      exact sum_le_sum (fun x hx => bridge_loss r cut side (mem_erase.mp hx).1)
    _ = _ := by
      have u := sum_erase_add _ c hz
      have t : c z = -3*(r.val:ℝ) := by simp [c, side]
      linarith

/-- Uniform failure of any full-size partition below the stated diameter. -/
def Obstruction (G : SimpleGraph V) (S : Finset V) (m r : ℕ) : Prop :=
  ∀ A B : Finset V, A ⊆ S → B ⊆ S → Disjoint A B → m ≤ A.card → m ≤ B.card →
    ∃ x y : V, ((x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)) ∧ 3*(r+1) ≤ G.dist x y

theorem obstruction_of_point {G : SimpleGraph V} {S : Finset V} {m r : ℕ}
    (hm : 2 ≤ m) (sz : S.card = 2*m)
    (x : V) (hx : x ∈ S) (far : ∀ y ∈ S, y ≠ x → 3*(r+1) ≤ G.dist x y) :
    Obstruction G S m r := by
  intro A B a b ab ha hb
  have full : A ∪ B = S := by
    apply eq_of_subset_of_card_le (union_subset a b)
    rw [card_union_of_disjoint ab,sz]
    omega
  have reach (U : Finset V) (s : U ⊆ S) (hu : m ≤ U.card) :
      ∃ y ∈ U, 3*(r+1) ≤ G.dist x y := by
    have ex : (U.erase x).Nonempty := by
      apply card_pos.mp
      by_cases h : x ∈ U
      · rw [card_erase_of_mem h];omega
      rw [erase_eq_of_notMem h];omega
    obtain ⟨y,hy⟩ := ex
    obtain ⟨ne,u⟩ := mem_erase.mp hy
    exact ⟨y,u,far y (s u) ne⟩
  have hx' : x ∈ A ∪ B := by rw [full];exact hx
  rcases mem_union.mp hx' with h|h
  · obtain ⟨y,u,v⟩ := reach A a ha
    exact ⟨x,y,.inl ⟨h,u⟩,v⟩
  obtain ⟨y,u,v⟩ := reach B b hb
  exact ⟨x,y,.inr ⟨h,u⟩,v⟩

theorem deficit_nonneg {G : SimpleGraph V} [Finite V] [Nontrivial V]
    (conn : G.Connected) (S : Finset V) {h : ℕ} (hh : 1 ≤ h) (param : coverMin G = h) :
    0 ≤ deficit G S h := by
  have t := (simultaneous conn).at_min.ordered_sum S (Set.subset_univ _)
  rw [param,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hh,Nat.cast_one,
    card_offDiag_real] at t
  unfold deficit W K
  linarith

/-- A finite family giving a cubic obstruction. Here n+1 is the cover
parameter and the number of terminals is 2m. -/
theorem finite_sharp (m n r : ℕ) (hm : 2 ≤ m) (hr : 2*r+1 ≤ n) :
    ∃ V : Type, ∃ G : SimpleGraph V, ∃ S : Finset V,
      Nontrivial V ∧ Finite V ∧ G.Connected ∧
      coverMin G = n+1 ∧ bipartiteOrder G - G.indepNum = n+1 ∧
      S.card = 2*m ∧ 0 ≤ deficit G S (n+1) ∧
      deficit G S (n+1) ≤ 3*(r:ℝ)+3*m ∧ Obstruction G S m r := by
  let X := Fin (2*m)
  let T := (univ : Finset X)
  have full : T.card = 2*m := by simp [T,X]
  obtain ⟨A,a,ha⟩ := exists_subset_card_eq (show m ≤ T.card by omega)
  have ex : (T \ A).Nonempty := by
    apply card_pos.mp
    rw [card_sdiff_of_subset a]
    omega
  obtain ⟨z,hz⟩ := ex
  have zm := (mem_sdiff.mp hz).1
  let cut (x : X) := decide (x ∈ A)
  have half : (T.filter (fun x => cut x = true)).card = m := by
    have he : T.filter (fun x => cut x = true) = A := by
      ext x
      simp only [mem_filter,cut,decide_eq_true_eq]
      exact ⟨And.right,fun h => ⟨a h,h⟩⟩
    rw [he,ha]
  have side : cut z = false := by simp [cut,(mem_sdiff.mp hz).2]
  let i : Sharp.Row n := ⟨r,by omega⟩
  let u := bridge X i
  let e : X ↪ Sharp.Node n X := ⟨Sharp.leaf n, Sharp.leaf_injective n⟩
  let S := insert u ((T.erase z).map e)
  let G := Sharp.graph n cut
  let _ : Nontrivial (Sharp.Node n X) := Sharp.node_nontrivial n X
  have ne : u ∉ (T.erase z).map e := by
    intro he
    obtain ⟨x,_,h⟩ := mem_map.mp he
    exact Sum.inl_ne_inr (Sum.inr.inj h.symm)
  have sz : S.card = 2*m := by
    unfold S
    rw [card_insert_of_notMem ne,card_map,card_erase_of_mem zm,full]
    omega
  obtain ⟨p,q⟩ := Sharp.parameters n cut
  have conn : G.Connected := Sharp.connected n cut
  refine ⟨Sharp.Node n X,G,S,inferInstance,inferInstance,conn,p,q,sz,
    deficit_nonneg conn S (by omega) p,bridge_total T cut z zm side half full i,?_⟩
  apply obstruction_of_point hm sz u (mem_insert_self _ _)
  intro y hy nn
  obtain ⟨x,_,hx⟩ := mem_map.mp ((mem_insert.mp hy).resolve_left nn)
  rw [← hx]
  exact bridge_far i hr cut x

#print axioms finite_sharp

/-- The dimensionless variable is δ³, exactly as in the statement in
Terminals.tex. The two error functions apply to this variable. -/
def ratio (G : SimpleGraph V) (S : Finset V) (h : ℕ) :=
  deficit G S h / (W S.card * h)

def Proposed (G : SimpleGraph V) (S : Finset V) (h : ℕ) (C : ℝ) (α β : ℝ → ℝ) : Prop :=
  ∃ A B : Finset V, A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧
    ((S.card/2:ℕ):ℝ) - C*S.card*(α (ratio G S h)) ≤ (A.card:ℝ) ∧
    ((S.card/2:ℕ):ℝ) - C*S.card*(α (ratio G S h)) ≤ (B.card:ℝ) ∧
    (∀ x ∈ A, ∀ y ∈ A, (G.dist x y:ℝ) ≤ C + C*h*(β (ratio G S h))) ∧
    (∀ x ∈ B, ∀ y ∈ B, (G.dist x y:ℝ) ≤ C + C*h*(β (ratio G S h)))

/-- Turning a total deficit estimate into a bound for the cube root. -/
theorem root_bound {m t u D A : ℝ} (hm : 2 ≤ m) (ht : 1 ≤ t) (hu : 1 ≤ u)
    (hA : 0 < A) (scale : 6*t ≤ A^3*u)
    (d0 : 0 ≤ D) (dub : D ≤ 3*(t*m^2)+3*m) :
    let w := 2*m*(2*m-1)/2
    let d := D/(w*(u*m^3+1))
    0 ≤ d ∧ m^3*d ≤ A^3 := by
  intro w d
  have pm : 0 < m := by linarith
  have pu : 0 < u := by linarith
  have m2 := pow_pos pm 2
  have m3 := pow_pos pm 3
  have un := mul_pos pu m3
  have hw : m^2 ≤ w := by unfold w; nlinarith
  have p := mul_pos (lt_of_lt_of_le m2 hw) (show 0 < u*m^3+1 by linarith)
  have pd : 0 ≤ d := div_nonneg d0 p.le
  refine ⟨pd,?_⟩
  have ub : D ≤ 6*t*m^2 := by
    nlinarith [mul_le_mul_of_nonneg_right ht m2.le]
  have z : m^3*d ≤ A^3 := by
    unfold d
    rw [← mul_div_assoc,div_le_iff₀ p]
    calc
      _ ≤ m^3*(6*t*m^2) := mul_le_mul_of_nonneg_left ub m3.le
      _ = 6*t*(m^2*m^3) := by ring
      _ ≤ A^3*u*(m^2*m^3) := mul_le_mul_of_nonneg_right scale (mul_pos m2 m3).le
      _ = A^3*(m^2*(u*m^3)) := by ring
      _ ≤ A^3*(w*(u*m^3+1)) := mul_le_mul_of_nonneg_left
        (mul_le_mul hw (by linarith) un.le (m2.le.trans hw)) (pow_nonneg hA.le _)
  exact z

/-- Both modulus functions are normalized by a common multiplicative
constant in Proposed. The endpoint means f(d)^3 = d near zero. -/
def CubeBound (f : ℝ → ℝ) : Prop :=
  ∀ d : ℝ, 0 ≤ d → d ≤ 1 → 0 ≤ f d ∧ (f d)^3 ≤ d

/-- An improvement of order little-o of the cube root, written without
transcendental functions. It is enough for the limit to hold from the right. -/
def Improved (f : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ d : ℝ, 0 ≤ d → d ≤ η → (f d)^3 ≤ ε*d

/-- Explicit power specialization. In particular any nonnegative f
satisfying f(d)^q = d^p with 3p > q obeys both conditions. -/
theorem improved_power {f : ℝ → ℝ} {p q : ℕ} (qn : 0 < q) (gt : q < 3*p)
    (bound : ∀ d : ℝ, 0 ≤ d → d ≤ 1 → 0 ≤ f d ∧ (f d)^q ≤ d^p) :
    CubeBound f ∧ Improved f := by
  have cmp (d : ℝ) (hd : 0 ≤ d) (le : d ≤ 1) (u : ℝ) (hu : 0 ≤ u) (small : d ≤ u^q) :
      (f d)^3 ≤ u*d := by
    have e : d^(3*p-q) ≤ d := by
      obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show 1 ≤ 3*p-q by omega)
      rw [hr,pow_add,pow_one]
      exact mul_le_of_le_one_right hd (pow_le_one₀ hd le)
    apply le_of_pow_le_pow_left₀ qn.ne' (mul_nonneg hu hd)
    calc
      _ = ((f d)^q)^3 := by rw [← pow_mul,← pow_mul,Nat.mul_comm 3 q]
      _ ≤ (d^p)^3 := pow_le_pow_left₀ (pow_nonneg (bound d hd le).1 q) (bound d hd le).2 _
      _ = d^(3*p-q)*d^q := by
        rw [← pow_mul,← pow_add,Nat.sub_add_cancel gt.le,Nat.mul_comm p 3]
      _ ≤ u^q*d^q := mul_le_mul_of_nonneg_right (e.trans small) (pow_nonneg hd q)
      _ = _ := (mul_pow _ _ _).symm
  constructor
  · intro d hd le
    refine ⟨(bound d hd le).1,?_⟩
    simpa using cmp d hd le 1 (by norm_num) (by simpa using le)
  · intro ε he
    refine ⟨min 1 (ε^q),lt_min (by norm_num) (pow_pos he _),?_⟩
    intro d hd hh
    exact cmp d hd (le_min_iff.mp hh).1 ε he.le (le_min_iff.mp hh).2

/-- A smaller order is only required on the side where the
chosen scale does not already beat the proposed constant. -/
theorem power_gate {A C R : ℝ} {f : ℝ → ℝ}
    (a : 0 < A) (c : 0 < C) (r : 0 < R)
    (hp : CubeBound f) (extra : Improved f ∨ C*A < R) :
    ∃ η : ℝ, 0 < η ∧ ∀ m d : ℝ, 0 ≤ m → 0 ≤ d → d ≤ η →
      m^3*d ≤ A^3 → C*m*f d < R := by
  rcases extra with better|ready
  · let E := (R/2)^3 / (C^3*A^3)
    have ca := mul_pos (pow_pos c 3) (pow_pos a 3)
    have e : 0 < E := div_pos (pow_pos (by linarith) _) ca
    obtain ⟨η,pe,sm⟩ := better E e
    refine ⟨η,pe,?_⟩
    intro m d hm hd le bound
    have ub : (C*m*f d)^3 ≤ (R/2)^3 := by
      calc
        _ = (C*m)^3*(f d)^3 := mul_pow _ _ _
        _ ≤ (C*m)^3*(E*d) :=
          mul_le_mul_of_nonneg_left (sm d hd le) (pow_nonneg (mul_nonneg c.le hm) _)
        _ = C^3*(m^3*d)*E := by ring
        _ ≤ C^3*A^3*E := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left bound (pow_nonneg c.le _)) e.le
        _ = _ := mul_div_cancel₀ _ ca.ne'
    have h := le_of_pow_le_pow_left₀ (show (3:ℕ) ≠ 0 by decide) (by linarith) ub
    linarith
  · refine ⟨1,by norm_num,?_⟩
    intro m d hm hd le bound
    have u : m*f d ≤ A := by
      apply le_of_pow_le_pow_left₀ (show (3:ℕ) ≠ 0 by decide) a.le
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left (hp d hd le).2 (pow_nonneg hm 3)).trans bound
    rw [mul_assoc]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left u c.le) ready

/-- Choose the position and length scales independently. A large
position factor is used against a stricter size exponent. A large
length factor is used against a stricter diameter exponent. -/
theorem choose_scales {C : ℝ} {α β : ℝ → ℝ} (hc : 0 < C)
    (inc : Improved α ∨ Improved β) :
    ∃ t u : ℕ, ∃ A : ℝ, 1 ≤ t ∧ 1 ≤ u ∧ 0 < A ∧
       6*(t:ℝ) ≤ A^3*(u:ℝ) ∧
       (Improved α ∨ 2*C*A < 1) ∧
       (Improved β ∨ (C*((u:ℝ)+1))*A < 2*t) := by
  obtain ⟨T,ht⟩ := exists_nat_gt (2*C+2)
  have ht1 : (1:ℝ) < T := by linarith
  have tp : (0:ℝ) < T := by linarith
  have tt : 1 < T := by exact_mod_cast ht1
  rcases inc with h|h
  · refine ⟨T^3,1,2*(T:ℝ),Nat.one_le_pow _ _ (by omega),le_rfl,by linarith,?_,.inl h,.inr ?_⟩
    · push_cast
      linarith [pow_pos tp 3]
    · push_cast
      have hh : 2*C < (T:ℝ)^2 := by nlinarith
      linarith [mul_lt_mul_of_pos_right hh tp]
  · refine ⟨1,(2*T)^3,1/(T:ℝ),le_rfl,Nat.one_le_pow _ _ (by omega),one_div_pos.mpr tp,?_,
       .inr ?_,.inl h⟩
    · push_cast
      field_simp
      norm_num
    · rw [← mul_div_assoc, mul_one,div_lt_iff₀ tp]
      linarith

theorem large_size {A C η : ℝ} (a : 0 < A) (c : 0 < C) (e : 0 < η) (N t : ℕ) :
    ∃ m : ℕ, 2 ≤ m ∧ N ≤ m ∧ 2*t+1 ≤ m ∧ C < m ∧
      ∀ d : ℝ, 0 ≤ d → (m:ℝ)^3*d ≤ A^3 → d ≤ η := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((N:ℝ)+2*t+2+C+A^3/η)
  have ar := div_pos (pow_pos a 3) e
  have t0 := Nat.cast_nonneg (α:=ℝ) t
  have n0 := Nat.cast_nonneg (α:=ℝ) N
  have lo : (N:ℝ)+2*t+2 ≤ m := by linarith
  have nn : N+2*t+2 ≤ m := by exact_mod_cast lo
  refine ⟨m,by omega,by omega,by omega,by linarith,?_⟩
  intro d d0 root
  have m0 : (0:ℝ) < m := by linarith
  have mm : (1:ℝ) ≤ m := by linarith
  have am : A^3 ≤ m*η := (div_le_iff₀ e).mp (by linarith)
  have big : (m:ℝ) ≤ (m:ℝ)^3 := by
    nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ (m:ℝ)^2 by nlinarith) m0.le]
  exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right big d0).trans (root.trans am)) m0

lemma scales_fit (m t u : ℕ) (hm : 2 ≤ m) (hu : 1 ≤ u) (big : 2*t+1 ≤ m) :
    2*(t*m^2)+1 ≤ u*m^3 := by
  have m2 : 1 ≤ m^2 := by nlinarith
  calc
    _ ≤ (2*t+1)*m^2 := by linarith
    _ ≤ m*m^2 := Nat.mul_le_mul_right _ big
    _ = m^3 := by ring
    _ ≤ u*m^3 := Nat.le_mul_of_pos_left _ hu

lemma size_integral {m n : ℕ} {C d : ℝ}
    (small : 2*C*m*d < 1)
    (bound : ((2*m/2:ℕ):ℝ)-C*((2*m:ℕ):ℝ)*d ≤ (n:ℝ)) :
    m ≤ n := by
  rw [show 2*m/2=m by omega,Nat.cast_mul,Nat.cast_ofNat] at bound
  by_contra x
  have hn : (n:ℝ)+1 ≤ m := by exact_mod_cast (show n+1 ≤ m by omega)
  linarith

lemma diam_small {m t u C d : ℝ} (hm : 2 ≤ m) (ht : 1 ≤ t)
    (hc : 0 < C) (lt : C < m) (d0 : 0 ≤ d)
    (small : C*(u+1)*m*d < 2*t) :
    C + C*(u*m^3+1)*d < 3*(t*m^2+1) := by
  have pm : 0 < m := by linarith
  have h2 := pow_pos pm 2
  have h3 : 1 ≤ m^3 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (show (1:ℝ) ≤ m by linarith) 3
    simpa using this
  have h : C*(u*m^3+1)*d ≤ C*(u+1)*m*d*m^2 := by
    linarith [mul_le_mul_of_nonneg_right h3 (mul_nonneg hc.le d0)]
  have l : C < t*m^2 := by nlinarith [mul_le_mul_of_nonneg_right ht h2.le]
  linarith [mul_lt_mul_of_pos_right small h2]

theorem obstruction_not_proposed {G : SimpleGraph V} {S : Finset V}
    {m n r : ℕ} {C : ℝ} {α β : ℝ → ℝ} (size : S.card = 2*m) (ob : Obstruction G S m r)
    (small : 2*C*m*(α (ratio G S (n+1))) < 1)
    (little : C+C*((n+1:ℕ):ℝ)*(β (ratio G S (n+1))) < 3*((r:ℝ)+1)) :
    ¬ Proposed G S (n+1) C α β := by
  rintro ⟨A,B,a,b,dis,la,lb,da,db⟩
  rw [size] at la lb
  obtain ⟨x,y,both,far⟩ := ob A B a b dis (size_integral small la) (size_integral small lb)
  have far' : 3*((r:ℝ)+1) ≤ (G.dist x y:ℝ) := by exact_mod_cast far
  rcases both with ⟨hx,hy⟩|⟨hx,hy⟩
  · exact (not_lt_of_ge far') (lt_of_le_of_lt (da x hx y hy) little)
  exact (not_lt_of_ge far') (lt_of_le_of_lt (db x hx y hy) little)

/-- A zero deficit cannot realize our obstructing family for r ≥ 1:
the exact endpoint of the positive stability theorem would give a
full partition with both diameters at most four. -/
theorem obstruction_positive {G : SimpleGraph V} [Finite V] [Nontrivial V]
    {S : Finset V} {m n r : ℕ} (conn : G.Connected) (hk : 4 ≤ S.card)
    (param : coverMin G = n+1) (sz : S.card = 2*m)
    (hr : 1 ≤ r) (ob : Obstruction G S m r) :
    0 < ratio G S (n+1) := by
  have pos : 0 < deficit G S (n+1) := by
    refine lt_of_le_of_ne (deficit_nonneg conn S (by omega) param) ?_
    intro z
    have eq : deficit G S (n+1) = W S.card*((n+1:ℕ):ℝ)*(0:ℝ)^3 := by simp [← z]
    obtain ⟨A,B,a,b,dis,la,lb,da,db,_⟩ :=
      Terminals.Tree.stability conn hk param.le 0 le_rfl (by norm_num) eq
    simp only [sz,show (2*m)/2=m by omega,mul_zero,sub_zero] at la lb
    have ma : m ≤ A.card := by exact_mod_cast la
    have mb : m ≤ B.card := by exact_mod_cast lb
    obtain ⟨x,y,both,far⟩ := ob A B a b dis ma mb
    have far' : (6:ℝ) ≤ G.dist x y := by exact_mod_cast (show 6 ≤ G.dist x y by omega)
    have small : (G.dist x y:ℝ) ≤ 4 := by
      rcases both with ⟨hx,hy⟩|⟨hx,hy⟩
      · simpa using da x hx y hy
      simpa using db x hx y hy
    linarith
  have hk' : (4:ℝ) ≤ S.card := by exact_mod_cast hk
  have wp : 0 < W S.card :=
    div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  exact div_pos pos (mul_pos wp (by exact_mod_cast (show 0 < n+1 by omega)))

/-- No increase of either exponent is possible even with arbitrary
constant factors and an additive diameter constant. The number of
terminals can be arbitrarily large, with normalized deficit arbitrarily
small. The graph realizes the same value of h for both parameters. -/
theorem sharp_exponents {C ε : ℝ} {α β : ℝ → ℝ} (hc : 0 < C) (he : 0 < ε)
    (ha : CubeBound α) (hb : CubeBound β) (inc : Improved α ∨ Improved β) (N : ℕ) :
    ∃ V : Type, ∃ G : SimpleGraph V, ∃ S : Finset V,
      Nontrivial V ∧ Finite V ∧ G.Connected ∧
      coverMin G = bipartiteOrder G - G.indepNum ∧
      4 ≤ S.card ∧ N ≤ S.card ∧ N ≤ coverMin G ∧ 0 < ratio G S (coverMin G) ∧
      ratio G S (coverMin G) ≤ ε ∧ ¬ Proposed G S (coverMin G) C α β := by
  obtain ⟨t,u,A,ht,hu,hA,sc,ca,cb⟩ := choose_scales hc inc
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hu' : (1:ℝ) ≤ u := by exact_mod_cast hu
  obtain ⟨ηa,pa,gateA⟩ := power_gate hA (show 0 < 2*C by linarith)
    (by norm_num : (0:ℝ) < 1) ha ca
  obtain ⟨ηb,pb,gateB⟩ := power_gate hA (mul_pos hc (show 0 < (u:ℝ)+1 by linarith))
    (show (0:ℝ) < 2*t by linarith) hb cb
  obtain ⟨m,hm,hmn,big,cm,limit⟩ :=
    large_size hA hc (lt_min (lt_min he (by norm_num : (0:ℝ) < 1)) (lt_min pa pb)) N t
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  let n := u*m^3
  let r := t*m^2
  obtain ⟨V,G,S,nt,fv,conn,param,gap,sz,d0,dub,ob⟩ :=
    finite_sharp m n r hm (scales_fit m t u hm hu big)
  let d := ratio G S (n+1)
  have lower : 0 ≤ d ∧ (m:ℝ)^3*d ≤ A^3 := by
    unfold d ratio W
    rw [sz]
    unfold n
    unfold r at dub
    push_cast at dub ⊢
    exact root_bound hm' ht' hu' hA sc d0 dub
  obtain ⟨pd,cube⟩ := lower
  obtain ⟨close,close'⟩ := le_min_iff.mp (limit d pd cube)
  have mn : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have small := gateA m d mn pd (le_min_iff.mp close').1 cube
  have small' := gateB m d mn pd (le_min_iff.mp close').2 cube
  have tiny : C + C*((n+1:ℕ):ℝ)*(β d) < 3*((r:ℝ)+1) := by
    unfold n r
    push_cast
    exact diam_small hm' ht' hc cm (hb d pd (le_min_iff.mp close).2).1 small'
  let _ : Finite V := fv
  let _ : Nontrivial V := nt
  have r1 : 1 ≤ r := by
    unfold r
    have tm : m^2 ≤ t*m^2 := Nat.le_mul_of_pos_left _ ht
    nlinarith
  have hN : N ≤ n+1 := by
    unfold n
    have big' := scales_fit m t u hm hu big
    have tm : m^2 ≤ t*m^2 := Nat.le_mul_of_pos_left _ ht
    nlinarith
  have strict := obstruction_positive conn (by omega : 4 ≤ S.card) param sz r1 ob
  refine ⟨V,G,S,nt,fv,conn,param.trans gap.symm,by omega,by omega,?_⟩
  rw [param]
  exact ⟨hN,strict,(le_min_iff.mp close).1,obstruction_not_proposed sz ob small tiny⟩

#print axioms improved_power
#print axioms obstruction_positive
#print axioms sharp_exponents

end
end Terminals.Stability


