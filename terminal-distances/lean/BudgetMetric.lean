import StabilityDefs

/-! A compatible finite cut list determines a tree grown by successive
    leaf additions. Constant cuts yield unoccupied leaves. -/
namespace Terminals.STBudget
open Finset SimpleGraph TerminalLaw Centers Stability
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open scoped Classical
variable {R : Type}

def extend (d : R → R → ℕ) (u : R) : Option R → Option R → ℕ
  | none, none => 0
  | none, some y => d u y + 1
  | some x, none => d x u + 1
  | some x, some y => d x y

/-- The witness is a one-point tree, or a smaller tree with a new leaf at u. -/
inductive TreeDistance : (R : Type) → (R → R → ℕ) → Prop
  | start : TreeDistance Unit (fun _ _ => 0)
  | leaf {T : Type} {d : T → T → ℕ} (u : T) (old : TreeDistance T d) :
      TreeDistance (Option T) (extend d u)

structure Geodesic (R : Type) (d : R → R → ℕ) : Prop where
  diag : ∀ i, d i i = 0
  symm : ∀ i j, d i j = d j i
  sep : ∀ i j, d i j = 0 → i = j
  lip : ∀ i j k, d j k = 1 → d i j ≤ d i k + 1
  step : ∀ i j, i ≠ j → ∃ k, d i k + 1 = d i j ∧ d k j = 1

theorem TreeDistance.geo {d : R → R → ℕ} (h : TreeDistance R d) : Geodesic R d := by
  induction h with
  | start =>
    exact ⟨fun _ => rfl,fun _ _ => rfl,fun _ _ _ => Subsingleton.elim _ _,
       fun _ _ _ _ => by decide,fun _ _ h => False.elim (h (Subsingleton.elim _ _))⟩
  | @leaf T d u _ ih =>
    refine ⟨?_,?_,?_,?_,?_⟩
    · rintro (_|i)
      · rfl
      · exact ih.diag i
    · rintro (_|i) (_|j) <;> simp [extend,ih.symm]
    · rintro (_|i) (_|j) <;> simp [extend]
      exact ih.sep i j
    · rintro (_|i) (_|j) (_|k) <;> simp only [extend] <;> intro H
      · omega
      · rw [ih.sep u k (by omega)];omega
      · rw [ih.sep j u (by omega),ih.diag]
      · have := ih.lip u j k H;omega
      · omega
      · rw [ih.sep u k (by omega)]
      · rw [ih.sep j u (by omega)];omega
      · exact ih.lip i j k H
    · rintro (_|i) (_|j) ne
      · exact False.elim (ne rfl)
      · by_cases eq : u=j
        · subst j
          exact ⟨none,by simp [extend,ih.diag]⟩
        obtain ⟨k,hk,hj⟩ := ih.step u j eq
        exact ⟨some k,by simp only [extend];omega,hj⟩
      · exact ⟨some u,rfl,by simp [extend,ih.diag]⟩
      · have n : i ≠ j := by intro e; exact ne (congrArg some e)
        obtain ⟨k,hk,hj⟩ := ih.step i j n
        exact ⟨some k,hk,hj⟩

variable {X : Type} {S : Finset X} {L : List (X → Bool)}

/-- In a smallest shore of any cut, each other cut has constant value. -/
theorem shore_constant (lam : laminar S L) {f : X → Bool} (hf : f ∈ L) {b : Bool}
    (small : ∀ g ∈ L, ∀ j, (shore S f b).card ≤ (shore S g j).card)
    {x y : X} (hx : x ∈ shore S f b) (hy : y ∈ shore S f b)
    {g : X → Bool} (hg : g ∈ L) : g x = g y := by
  obtain ⟨i,j,h⟩ := lam f hf g hg
  by_cases e : b=i
  · subst i
    simp only [shore,mem_filter] at hx hy
    exact (h x hx.1 hx.2).trans (h y hy.1 hy.2).symm
  have sub : shore S g (!j) ⊆ shore S f b := by
    intro z hz
    obtain ⟨hs,hg'⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨hs,?_⟩
    have ne : f z ≠ i := fun hi => by rw [h z hs hi] at hg'; simp at hg'
    cases b <;> cases i <;> cases t : f z <;> simp_all
  have he := Finset.eq_of_subset_of_card_le sub (small g hg _)
  rw [← he] at hx hy
  exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm

theorem min_shore (S : Finset X) (L : List (X → Bool)) (hne : L ≠ []) :
    ∃ f ∈ L, ∃ b, ∀ g ∈ L, ∀ j, (shore S f b).card ≤ (shore S g j).card := by
  have ne : (L.toFinset ×ˢ (univ : Finset Bool)).Nonempty := by
    obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil L hne
    exact ⟨(t,true),by simp [ht]⟩
  obtain ⟨⟨f,b⟩,hfb,hmin⟩ := Finset.exists_min_image _
    (fun p : (X → Bool) × Bool => (shore S p.1 p.2).card) ne
  exact ⟨f,by simpa using (mem_product.mp hfb).1,b,fun g hg j => hmin (g,j) (by simp [hg])⟩

lemma zero_steps {x y : X} (same : ∀ f ∈ L, f x=f y) : steps L x y = 0 := by
  induction L with
  | nil => simp [steps]
  | cons f L ih =>
    have eq := same f (by simp)
    have h := ih (fun g hg => same g (by simp [hg]))
    simpa [steps,sep,eq] using h

lemma steps_symm (L : List (X → Bool)) (x y : X) : steps L x y = steps L y x := by
  unfold steps
  simp only [sep, eq_comm]

/-- Exact tree realization by a leaf extension at every induction step.
    Assignments may repeat; the final terminal leaves are distinct. -/
theorem metric (S : Finset X) (L : List (X → Bool)) (lam : laminar S L) :
    ∃ (R : Type) (_ : Fintype R) (_ : Nonempty R) (d : R → R → ℕ) (j : X → R),
       TreeDistance R d ∧ Fintype.card R = L.length+1 ∧
       ∀ x ∈ S, ∀ y ∈ S, (d (j x) (j y):ℝ) = steps L x y := by
  generalize eqn : L.length=n
  induction n using Nat.strongRecOn generalizing L with
  | ind n ih =>
    subst n
    by_cases empty : L=[]
    · subst L
      exact ⟨Unit,inferInstance,inferInstance,fun _ _ => 0,fun _ => (),
        .start,by simp,by simp [steps]⟩
    obtain ⟨f,hf,b,small⟩ := min_shore S L empty
    let L' := L.erase f
    have pr : L.Perm (f::L') := List.perm_cons_erase hf
    have sub : ∀ g ∈ L',g ∈ L := fun g hg => pr.mem_iff.mpr (by simp [hg])
    have lam' : laminar S L' := fun g hg h hh => lam g (sub g hg) h (sub h hh)
    have len : L.length=L'.length+1 := pr.length_eq
    obtain ⟨R,_,_,d,j,tree,card,old⟩ := ih L'.length (by omega) L' lam' rfl
    have one : ∃ t : R, ∀ x ∈ S, f x = b → j x=t := by
      by_cases existsX : (shore S f b).Nonempty
      · obtain ⟨x,hx⟩ := existsX
        refine ⟨j x,?_⟩
        intro y hy he
        have hxy := zero_steps (L:=L') (x:=y) (y:=x) (fun g hg =>
          shore_constant lam hf small (mem_filter.mpr ⟨hy,he⟩) hx (sub g hg))
        have hh := (old y hy x (mem_filter.mp hx).1).trans hxy
        exact tree.geo.sep _ _ (by exact_mod_cast hh)
      · exact ⟨Classical.arbitrary R,fun x hx he =>
          False.elim (existsX ⟨x,mem_filter.mpr ⟨hx,he⟩⟩)⟩
    obtain ⟨t,collapse⟩ := one
    let j' (x : X) := if f x = b then (none : Option R) else some (j x)
    refine ⟨Option R,inferInstance,inferInstance,extend d t,j',.leaf t tree,?_,?_⟩
    · simp [card,len]
    intro x hx y hy
    have split : steps L x y = sep f x y + steps L' x y :=
      (pr.map (fun h => sep h x y)).sum_eq
    rw [split,← old x hx y hy]
    by_cases ex : f x=b
    · by_cases ey : f y=b
      · simp [j',ex,ey,extend,collapse x hx ex,collapse y hy ey,tree.geo.diag,sep]
      · simp [j',ex,ey,extend,collapse x hx ex,sep,Ne.symm ey,add_comm]
    · by_cases ey : f y=b
      · simp [j',ex,ey,extend,collapse y hy ey,sep,add_comm]
      have eq : f x=f y := by cases b <;> cases u : f x <;> cases v : f y <;> simp_all
      simp [j',ey,extend,sep,eq]

#print axioms metric
#print axioms TreeDistance.geo
#print axioms shore_constant
end
end Terminals.STBudget
