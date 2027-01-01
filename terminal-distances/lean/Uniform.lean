import EqMain
import CardinalStability
import BudgetExact

/-! Complete-demand equality for terminal sets of order at least four.
A compatible list of balanced cuts has two outer groups. Equal endpoints
are handled by taking an arbitrary balanced partition when the list is empty.
-/

namespace Terminals.Uniform
open SimpleGraph TerminalLaw Finset Centers Stability STBudget Tight
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {S A B : Finset V}
  {h : ℕ} {L : List (V → Bool)}

/-- In odd order the remaining point may be at either endpoint or in
the interior. A single position j works for every pair of endpoints. -/
def Configuration (G : SimpleGraph V) (S : Finset V) (h : ℕ) : Prop :=
  ∃ A B : Finset V, A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧
    A.card = S.card/2 ∧ B.card = S.card/2 ∧
    (S \ (A ∪ B)).card = S.card%2 ∧
    (∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.dist x y = 3) ∧
    (∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.dist x y = 3) ∧
    (∀ x ∈ A, ∀ y ∈ B, G.dist x y = 3*h) ∧
    (∀ z ∈ S \ (A ∪ B), ∃ j : ℕ, j < h ∧
      (∀ x ∈ A, G.dist x z = 3*(j+1)) ∧
      (∀ y ∈ B, G.dist z y = 3*(h-j)) ∧
      (∀ x ∈ A, ∀ y ∈ B, G.dist x z + G.dist z y = 3*h+3))

/-- Uniform specialization of the weighted equality theorem. -/
theorem witness_iff [Fintype V] [Nontrivial V] (conn : G.Connected)
    (hk : 4 ≤ S.card) (cap : coverMin G ≤ h) :
    deficit G S h = 0 ↔
    ∃ L, List.length L = h-1 ∧ laminar univ L ∧
       OptimalList G S.offDiag Prod.fst Prod.snd (fun _ => 1) (2*K S.card) L := by
  have hh : 1 ≤ h := (coverMin_pos conn).trans cap
  have card : (4:ℝ) ≤ S.card := by exact_mod_cast hk
  have pos : 0 < ∑ _i ∈ S.offDiag, (1:ℝ) := by
    rw [sum_const,nsmul_eq_mul,mul_one,card_offDiag_real]
    exact mul_pos (by linarith) (by linarith)
  have bd (f : V → Bool) : (∑ i ∈ S.offDiag, (1:ℝ)*sep f i.1 i.2) ≤ 2*K S.card := by
    simpa only [one_mul,K] using sep_offDiag_le S f
  rw [← equality_iff conn cap S.offDiag Prod.fst Prod.snd (fun _ => 1) (2*K S.card)
    (fun _ _ => zero_le_one) (fun _ hi => (mem_offDiag.mp hi).2.2) pos bd]
  have eq := deficit_eq G S h
  unfold STBudget.dist at eq
  simp only [one_mul,sum_const,nsmul_eq_mul,mul_one,Nat.cast_sub hh,Nat.cast_one]
  constructor <;> intro H <;> linarith

theorem cut_good {f : V → Bool} (mx : cutscore S f = 2*K S.card) :
    Good S 0 f := by
  by_contra neg
  have h := bad_expensive (le_refl 0) neg
  norm_num at h
  linarith [score_eq S f]

theorem trim (hk : 4 ≤ S.card) (lam : laminar S L) (ok : ∀ f ∈ L, Good S 0 f) :
    ∃ A B : Finset V, A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧
    A.card = S.card/2 ∧ B.card = S.card/2 ∧ Opposite L A B := by
  by_cases nil : L = []
  · subst L
    obtain ⟨A,a,ma⟩ := exists_subset_card_eq (show S.card/2 ≤ S.card by omega)
    have hh : S.card/2 ≤ (S \ A).card := by rw [card_sdiff_of_subset a,ma]; omega
    obtain ⟨B,b,mb⟩ := exists_subset_card_eq hh
    exact ⟨A,B,a,fun _ hy => (mem_sdiff.mp (b hy)).1,
      disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp (b hy)).2 hx),ma,mb,by simp [Opposite]⟩
  obtain ⟨U,W',u,w,dis,lu,lw,op⟩ := outer_shores S L 0 hk (by norm_num)
    lam (List.length_pos_iff.mpr nil) ok
  simp only [mul_zero,sub_zero] at lu lw
  obtain ⟨A,a,ma⟩ := exists_subset_card_eq (show S.card/2 ≤ U.card by exact_mod_cast lu)
  obtain ⟨B,b,mb⟩ := exists_subset_card_eq (show S.card/2 ≤ W'.card by exact_mod_cast lw)
  refine ⟨A,B,Subset.trans a u,Subset.trans b w,dis.mono a b,ma,mb,?_⟩
  intro f hf
  obtain ⟨i,p,q⟩ := op f hf
  exact ⟨i,fun x hx => p x (a hx),fun y hy => q y (b hy)⟩

theorem inside_steps (L : List (V → Bool)) (x y : V)
    (same : ∀ f ∈ L, f x = f y) : steps L x y = 0 := by
  induction L with
  | nil => rfl
  | cons f L ih =>
    rw [List.forall_mem_cons] at same
    change sep f x y + steps L x y = 0
    simp [sep,same.1,ih same.2]

theorem across_steps (L : List (V → Bool)) (x y : V)
    (diff : ∀ f ∈ L, f x ≠ f y) : steps L x y = L.length := by
  induction L with
  | nil => simp [steps]
  | cons f L ih =>
    rw [List.forall_mem_cons] at diff
    change sep f x y + steps L x y = _
    simp [sep,diff.1,ih diff.2,add_comm]

/-- Count cuts between the left group and the extra terminal, with
one unit assigned to exactly one of the two sides at each step. -/
theorem position (op : Opposite L A B) (z : V) :
    ∃ j : ℕ, j ≤ L.length ∧ (∀ x ∈ A, steps L x z = j) ∧
      (∀ y ∈ B, steps L z y = ((L.length-j:ℕ):ℝ)) := by
  induction L with
  | nil => exact ⟨0,le_rfl,by simp [steps],by simp [steps]⟩
  | cons f L ih =>
    obtain ⟨i,p,q⟩ := op f (List.mem_cons_self ..)
    obtain ⟨j,hj,a,b⟩ := ih (fun c hc => op c (List.mem_cons_of_mem _ hc))
    have step (x y : V) : steps (f::L) x y = sep f x y + steps L x y := rfl
    by_cases hz : f z = i
    · refine ⟨j,by simp only [List.length_cons]; omega,?_,?_⟩
      · intro x hx
        rw [step,a x hx]
        simp [sep,p x hx,hz]
      intro y hy
      rw [step,b y hy,List.length_cons,show L.length+1-j=L.length-j+1 by omega]
      cases i <;> simp [sep,hz,q y hy,add_comm]
    · refine ⟨j+1,by simp only [List.length_cons];omega,?_,?_⟩
      · intro x hx
        rw [step,a x hx]
        simp [sep,p x hx,Ne.symm hz,add_comm]
      intro y hy
      rw [step,b y hy,List.length_cons,show L.length+1-(j+1)=L.length-j by omega]
      simp [sep,bool_other hz,q y hy]

theorem uniform [Fintype V] [Nontrivial V] (conn : G.Connected)
    (hk : 4 ≤ S.card) (cap : coverMin G ≤ h) (eq : deficit G S h = 0) :
    Configuration G S h := by
  obtain ⟨L,hl,lam,exactPairs,mx⟩ := (witness_iff conn hk cap).mp eq
  have hh : 1 ≤ h := (coverMin_pos conn).trans cap
  have ls : laminar S L := by
    intro f hf g hg
    obtain ⟨i,j,e⟩ := lam f hf g hg
    exact ⟨i,j,fun x _ => e x (mem_univ _)⟩
  have ok : ∀ f ∈ L, Good S 0 f := by
    intro f hf
    apply cut_good
    simpa only [one_mul,cutscore] using mx f hf
  obtain ⟨A,B,a,b,dis,ma,mb,op⟩ := trim hk ls ok
  have d (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S) (ne : x ≠ y) :
      (G.dist x y:ℝ) = 3+3*steps L x y :=
    exactPairs (x,y) (mem_offDiag.mpr ⟨hx,hy,ne⟩) zero_lt_one
  have left (x : V) (hx : x ∈ A) (y : V) (hy : y ∈ A) (ne : x ≠ y) :
      G.dist x y = 3 := by
    have e := d x (a hx) y (a hy) ne
    rw [inside_steps L x y, mul_zero,add_zero] at e
    · exact_mod_cast e
    intro f hf
    obtain ⟨_,u,_⟩ := op f hf
    exact (u x hx).trans (u y hy).symm
  have right (x : V) (hx : x ∈ B) (y : V) (hy : y ∈ B) (ne : x ≠ y) :
      G.dist x y = 3 := by
    have e := d x (b hx) y (b hy) ne
    rw [inside_steps L x y, mul_zero,add_zero] at e
    · exact_mod_cast e
    intro f hf
    obtain ⟨_,_,u⟩ := op f hf
    exact (u x hx).trans (u y hy).symm
  have cross (x : V) (hx : x ∈ A) (y : V) (hy : y ∈ B) : G.dist x y = 3*h := by
    have ne : x ≠ y := fun e => disjoint_left.mp dis hx (e.symm ▸ hy)
    have e := d x (a hx) y (b hy) ne
    rw [across_steps L x y,hl,Nat.cast_sub hh,Nat.cast_one] at e
    · exact_mod_cast (show (G.dist x y:ℝ) = 3*h by linarith)
    intro f hf
    obtain ⟨i,u,v⟩ := op f hf
    rw [u x hx,v y hy]
    cases i <;> simp
  refine ⟨A,B,a,b,dis,ma,mb,?_,left,right,cross,?_⟩
  · rw [card_sdiff_of_subset (union_subset a b),card_union_of_disjoint dis,ma,mb]
    omega
  intro z hz
  obtain ⟨zs,zu⟩ := mem_sdiff.mp hz
  obtain ⟨j,hj,p,q⟩ := position op z
  have l (x : V) (hx : x ∈ A) : G.dist x z = 3*(j+1) := by
    have ne : x ≠ z := fun e => zu (mem_union.mpr (.inl (e ▸ hx)))
    have e := d x (a hx) z zs ne
    rw [p x hx] at e
    exact_mod_cast (show (G.dist x z:ℝ) = 3*((j:ℝ)+1) by linarith)
  have r (y : V) (hy : y ∈ B) : G.dist z y = 3*(h-j) := by
    have ne : z ≠ y := fun e => zu (mem_union.mpr (.inr (e.symm ▸ hy)))
    have e := d z zs y (b hy) ne
    rw [q y hy] at e
    have eq' : G.dist z y = 3 + 3*(L.length-j) := by exact_mod_cast e
    omega
  refine ⟨j,by omega,l,r,?_⟩
  intro x hx y hy
  rw [l x hx,r y hy]
  omega

#print axioms uniform

lemma within_sum (inside : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.dist x y = 3) :
    (∑ x ∈ A, ∑ y ∈ A, (G.dist x y:ℝ)) = 3*(A.card:ℝ)*(A.card-1:ℝ) := by
  rw [← sum_offDiag_eq A (fun x y => (G.dist x y:ℝ)) (by simp)]
  calc
    _ = ∑ _p ∈ A.offDiag, (3:ℝ) := by
      apply sum_congr rfl
      intro p hp
      obtain ⟨x,y,n⟩ := mem_offDiag.mp hp
      exact_mod_cast inside p.1 x p.2 y n
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_offDiag_real];ring

lemma across_sum (cross : ∀ x ∈ A, ∀ y ∈ B, G.dist x y = 3*h) :
    (∑ x ∈ A, ∑ y ∈ B, (G.dist x y:ℝ)) = (A.card:ℝ)*B.card*(3*h) := by
  calc
    _ = ∑ _x ∈ A, ∑ _y ∈ B, (3:ℝ)*h := by
      apply sum_congr rfl
      intro x hx
      apply sum_congr rfl
      intro y hy
      exact_mod_cast cross x hx y hy
    _ = _ := by simp only [sum_const,nsmul_eq_mul];ring

lemma sum_new (G : SimpleGraph V) (T : Finset V) (z : V) (n : z ∉ T) :
    (∑ x ∈ insert z T, ∑ y ∈ insert z T, (G.dist x y:ℝ)) =
    (∑ x ∈ T, ∑ y ∈ T, (G.dist x y:ℝ)) + 2*(∑ y ∈ T, (G.dist z y:ℝ)) := by
  rw [sum_insert n]
  simp_rw [sum_insert n]
  have rev : (∑ x ∈ T, (G.dist x z:ℝ)) = ∑ x ∈ T, (G.dist z x:ℝ) :=
    sum_congr rfl fun x _ => by rw [G.dist_comm]
  rw [G.dist_self, Nat.cast_zero,sum_add_distrib,rev]
  ring

/-- Sufficiency follows just by counting distances in the two groups
and the optional remaining point. No cut construction is needed. -/
theorem configuration_suffices (cf : Configuration G S h) : deficit G S h = 0 := by
  obtain ⟨A,B,a,b,dis,ma,mb,sz,left,right,cross,extra⟩ := cf
  let m := S.card/2
  have AB : A ∪ B ⊆ S := union_subset a b
  have rev (y : V) (hy : y ∈ B) (x : V) (hx : x ∈ A) : G.dist y x = 3*h := by
    rw [G.dist_comm,cross x hx y hy]
  have su : (∑ x ∈ A ∪ B, ∑ y ∈ A ∪ B, (G.dist x y:ℝ)) =
      6*(m:ℝ)*(m-1:ℝ) + 6*(h:ℝ)*m^2 := by
    simp_rw [sum_union dis,sum_add_distrib]
    rw [within_sum left,within_sum right,across_sum cross,across_sum rev,ma,mb]
    unfold m
    ring
  have sum : (∑ x ∈ S, ∑ y ∈ S, (G.dist x y:ℝ)) =
      6*(m:ℝ)*(m-1:ℝ) + 6*(h:ℝ)*m^2 + 2*((S.card%2:ℕ):ℝ)*m*(3*(h:ℝ)+3) := by
    by_cases even : S.card % 2 = 0
    · have eq : A ∪ B = S := by
        apply eq_of_subset_of_card_le AB
        rw [card_union_of_disjoint dis,ma,mb]
        omega
      rw [eq] at su
      simpa only [even,Nat.cast_zero,mul_zero,zero_mul,add_zero] using su
    have odd : S.card%2 = 1 := by omega
    rw [odd] at sz
    obtain ⟨z,hz⟩ := card_eq_one.mp sz
    have zm : z ∈ S \ (A ∪ B) := by rw [hz];simp
    obtain ⟨j,hj,p,q,_⟩ := extra z zm
    have nz := (mem_sdiff.mp zm).2
    have eq : S = insert z (A ∪ B) := by
      ext x
      constructor
      · intro hx
        by_cases f : x ∈ A ∪ B
        · exact mem_insert_of_mem f
        have h : x ∈ S \ (A ∪ B) := mem_sdiff.mpr ⟨hx,f⟩
        rw [hz,mem_singleton] at h
        exact mem_insert.mpr (.inl h)
      intro hx
      rcases mem_insert.mp hx with rfl|e
      · exact (mem_sdiff.mp zm).1
      exact AB e
    have r : (∑ x ∈ A ∪ B, (G.dist z x:ℝ)) = (m:ℝ)*(3*(h:ℝ)+3) := by
      have ha (x : V) (hx : x ∈ A) : (G.dist z x:ℝ) = 3*((j:ℝ)+1) := by
        rw [G.dist_comm]
        exact_mod_cast p x hx
      have hb (x : V) (hx : x ∈ B) : (G.dist z x:ℝ) = 3*((h:ℝ)-j) := by
        rw [q x hx,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hj.le]
      rw [sum_union dis,sum_congr rfl ha,sum_congr rfl hb,
        sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul,ma,mb]
      unfold m
      ring
    rw [odd,Nat.cast_one]
    rw [eq,sum_new G _ z nz,su,r]
    ring
  unfold deficit W
  rw [sum,K_formula]
  have split : (S.card:ℝ) = 2*(m:ℝ)+((S.card%2:ℕ):ℝ) := by
    exact_mod_cast (show S.card = 2*m+S.card%2 by unfold m;omega)
  change 3*((S.card:ℝ)*((S.card:ℝ)-1)/2)+3*((h:ℝ)-1)*((m:ℝ)*(S.card-m:ℝ))-_ = 0
  rw [split]
  rcases (show S.card%2=0 ∨ S.card%2=1 by omega) with odd|odd <;>
    rw [odd] <;> push_cast <;> ring

theorem uniform_iff [Fintype V] [Nontrivial V] (conn : G.Connected)
    (hk : 4 ≤ S.card) (cap : coverMin G ≤ h) :
    deficit G S h = 0 ↔ Configuration G S h :=
  ⟨uniform conn hk cap, configuration_suffices⟩

#print axioms configuration_suffices
#print axioms uniform_iff
end
end Terminals.Uniform
