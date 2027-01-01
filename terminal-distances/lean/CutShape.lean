import EqMain

/-! Full support: a compatible list of maximum cuts uses at most three
distinct unordered terminal bipartitions. The proof uses triple parity
and the four-region inequality, without reconstructing the tree. -/
namespace Terminals.CutShape
open Finset SimpleGraph TerminalLaw Stability Centers Tight
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open scoped Classical
universe u

variable {V : Type u} {S : Finset V} {w : V × V → ℝ} {M : ℝ}
variable {L : List (V → Bool)} {a b : V} {f g h : V → Bool}

def score (S : Finset V) (w : V × V → ℝ) (f : V → Bool) :=
  ∑ p ∈ S.offDiag, w p * sep f p.1 p.2

def par (f g : V → Bool) (x : V) := Bool.xor (f x) (g x)

def side (S : Finset V) (a : V) (f : V → Bool) :=
  S.filter (fun x => f x ≠ f a)

def splits (S : Finset V) (a : V) (L : List (V → Bool)) :=
  L.toFinset.image (side S a)

def Full (S : Finset V) (w : V × V → ℝ) := ∀ p ∈ S.offDiag, 0 < w p

def Maximal (S : Finset V) (w : V × V → ℝ) (M : ℝ) :=
  ∀ c : V → Bool, score S w c ≤ M

lemma par_eq (f g : V → Bool) (x y : V) :
    par f g x = par f g y ↔ (f x = f y ↔ g x = g y) := by
  unfold par
  cases f x <;> cases f y <;> cases g x <;> cases g y <;> decide

lemma same_away {r s t : Bool} (hr : r ≠ t) (hs : s ≠ t) : r = s := by
  cases r <;> cases s <;> cases t <;> simp_all

lemma same_sep (root : V) (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S)
    (eq : side S root f = side S root g) :
    (f x = f y ↔ g x = g y) := by
  have E (z : V) (hz : z ∈ S) : (f z = f root ↔ g z = g root) := by
    have hh := show z ∈ side S root f ↔ z ∈ side S root g by rw [eq]
    exact not_iff_not.mp (by simpa [side,hz] using hh)
  have T (r : V → Bool) : (r x = r y ↔ (r x = r root ↔ r y = r root)) := by
    cases r x <;> cases r y <;> cases r root <;> decide
  rw [T f,T g,E x hx,E y hy]

/-- Orienting at a different terminal leaves the equality relation unchanged. -/
lemma move_root {root : V} (ha : a ∈ S)
    (eq : side S root f = side S root g) : side S a f = side S a g := by
  ext x
  by_cases hx : x ∈ S
  · simp [side,hx,same_sep root x hx a ha eq]
  simp [side,hx]

/-- The cuts that separate the same pair are nested after orienting at the pair. -/
lemma comparable (lam : laminar S L) (hf : f ∈ L) (hg : g ∈ L)
    (ha : a ∈ S) (hb : b ∈ S) (df : f a ≠ f b) (dg : g a ≠ g b) :
    side S a f ⊆ side S a g ∨ side S a g ⊆ side S a f := by
  obtain ⟨i,j,H⟩ := lam f hf g hg
  by_cases m : f a = i
  · right
    intro x hx
    obtain ⟨xs,d⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨xs,fun e => d ((H x xs (e.trans m)).trans (H a ha m).symm)⟩
  left
  have bi := same_away (Ne.symm df) (Ne.symm m)
  intro x hx
  obtain ⟨xs,d⟩ := mem_filter.mp hx
  have xi := same_away d (Ne.symm m)
  have eg := (H x xs xi).trans (H b hb bi).symm
  exact mem_filter.mpr ⟨xs,fun e => dg (e.symm.trans eg)⟩

lemma monotone {x : V} (xs : x ∈ S) (sub : side S a f ⊆ side S a g)
    (d : f x ≠ f a) : g x ≠ g a :=
  (mem_filter.mp (sub (mem_filter.mpr ⟨xs,d⟩))).2

lemma stratum (sub : side S a f ⊆ side S a g) (ne : side S a f ≠ side S a g) :
    ∃ x ∈ S, f x = f a ∧ g x ≠ g a := by
  by_contra bad
  apply ne
  refine Subset.antisymm sub ?_
  intro x hx
  obtain ⟨xs,d⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨xs,fun eq => bad ⟨x,xs,eq,d⟩⟩

lemma chain_middle (fg : side S a f ⊆ side S a g) (gh : side S a g ⊆ side S a h)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) (df : f x ≠ f y) (dh : h x ≠ h y) :
    g x ≠ g y := by
  intro eq
  by_cases u : g x = g a
  · have ux : f x = f a := by_contra fun t => monotone hx fg t u
    have uy : f y = f a := by_contra fun t => monotone hy fg t (eq.symm.trans u)
    exact df (ux.trans uy.symm)
  exact dh (same_away (monotone hx gh u) (monotone hy gh (eq ▸ u)))

lemma four_region (x y : V)
    (mid : f x ≠ f y → h x ≠ h y → g x ≠ g y) :
    sep f x y + sep h x y ≤ sep (par (par f g) h) x y + sep g x y := by
  by_cases hf : f x = f y <;> by_cases hg : g x = g y <;> by_cases hh : h x = h y
    <;> simp [sep,par_eq,hf,hg,hh] at mid ⊢

/-- A strict chain with all three cuts optimal cannot have two nonempty
middle strata. Equivalently, in a nested optimal chain one cut repeats. -/
theorem no_chain (pos : Full S w) (mx : Maximal S w M)
    (mf : score S w f = M) (mg : score S w g = M) (mh : score S w h = M)
    (fg : side S a f ⊆ side S a g) (gh : side S a g ⊆ side S a h)
    (nf : side S a f ≠ side S a g) (ng : side S a g ≠ side S a h) : False := by
  obtain ⟨x,hx,fx,gx⟩ := stratum fg nf
  obtain ⟨y,hy,gy,hy'⟩ := stratum gh ng
  have gyx : g x ≠ g y := fun e => gx (e.trans gy)
  have fxy : f x = f y := by
    by_contra ne
    exact monotone hy fg (fun e => ne (fx.trans e.symm)) gy
  have hxy : h x = h y := same_away (monotone hx gh gx) hy'
  have sep' : (x,y) ∈ S.offDiag :=
    mem_offDiag.mpr ⟨hx,hy,fun e => gyx (congrArg g e)⟩
  let q := par (par f g) h
  have improve : score S w f + score S w h < score S w q + score S w g := by
    unfold score
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_lt_sum
    · intro p hp
      rw [← mul_add,← mul_add]
      obtain ⟨u,v,_⟩ := mem_offDiag.mp hp
      exact mul_le_mul_of_nonneg_left (four_region _ _ (chain_middle fg gh u v)) (pos p hp).le
    · refine ⟨(x,y),sep',?_⟩
      simp only [q,sep,par_eq]
      simp [fxy,gyx,hxy]
      linarith [pos _ sep']
  linarith [mx q]

lemma no_antipodes (pos : Full S w) (mx : Maximal S w M)
    (lam : laminar S L) (hf : f ∈ L) (hg : g ∈ L) (hh : h ∈ L)
    (mf : score S w f = M) (mg : score S w g = M) (mh : score S w h = M)
    (root : V) (hr : root ∈ S)
    (nfg : side S root f ≠ side S root g) (ngh : side S root g ≠ side S root h)
    (nfh : side S root f ≠ side S root h)
    (ha : a ∈ S) (hb : b ∈ S)
    (df : f a ≠ f b) (dg : g a ≠ g b) (dh : h a ≠ h b) : False := by
  have fg : side S a f ≠ side S a g := fun eq => nfg (move_root hr eq)
  have gh : side S a g ≠ side S a h := fun eq => ngh (move_root hr eq)
  have fh : side S a f ≠ side S a h := fun eq => nfh (move_root hr eq)
  rcases comparable lam hf hg ha hb df dg with l|l
  · rcases comparable lam hg hh ha hb dg dh with u|u
    · exact no_chain pos mx mf mg mh l u fg gh
    rcases comparable lam hf hh ha hb df dh with v|v
    · exact no_chain pos mx mf mh mg v u fh (Ne.symm gh)
    · exact no_chain pos mx mh mf mg v l (Ne.symm fh) fg
  rcases comparable lam hf hh ha hb df dh with v|v
  · exact no_chain pos mx mg mf mh l v (Ne.symm fg) fh
  rcases comparable lam hg hh ha hb dg dh with u|u
  · exact no_chain pos mx mg mh mf u v gh (Ne.symm fh)
  · exact no_chain pos mx mh mg mf u l (Ne.symm gh) (Ne.symm fg)

/-- Without antipodes, the three pairwise xor cuts have total
separation equal to the three original cuts plus the triple xor. -/
lemma parity_identity (x y : V)
    (no : f x ≠ f y → g x ≠ g y → h x ≠ h y → False) :
    sep f x y + sep g x y + sep h x y + sep (par (par f g) h) x y =
      sep (par f g) x y + sep (par f h) x y + sep (par g h) x y := by
  by_cases hf : f x = f y <;> by_cases hg : g x = g y <;> by_cases hh : h x = h y
    <;> simp [sep,par_eq,hf,hg,hh] at no ⊢

theorem triple_zero (pos : Full S w) (mx : Maximal S w M)
    (mf : score S w f = M) (mg : score S w g = M) (mh : score S w h = M)
    (no : ∀ a ∈ S, ∀ b ∈ S, f a ≠ f b → g a ≠ g b → h a ≠ h b → False) :
    score S w (par (par f g) h) = 0 := by
  have eq : score S w f + score S w g + score S w h + score S w (par (par f g) h) =
      score S w (par f g) + score S w (par f h) + score S w (par g h) := by
    unfold score
    simp only [← sum_add_distrib,← mul_add]
    apply sum_congr rfl
    intro p hp
    obtain ⟨x,y,_⟩ := mem_offDiag.mp hp
    exact congrArg (fun z => w p*z) (parity_identity _ _ (no _ x _ y))
  have ge : 0 ≤ score S w (par (par f g) h) := by
    apply sum_nonneg
    intro p hp
    apply mul_nonneg (pos p hp).le
    unfold sep
    split <;> norm_num
  linarith [mx (par f g),mx (par f h),mx (par g h)]

lemma constant_of_zero (pos : Full S w) (z : score S w f = 0) :
    ∀ x ∈ S, ∀ y ∈ S, f x = f y := by
  have nonneg (p : V × V) (hp : p ∈ S.offDiag) : 0 ≤ w p*sep f p.1 p.2 := by
    apply mul_nonneg (pos p hp).le
    unfold sep
    split <;> norm_num
  intro x hx y hy
  by_contra ne
  have p : (x,y) ∈ S.offDiag := mem_offDiag.mpr ⟨hx,hy,fun e => ne (congrArg f e)⟩
  have e := (sum_eq_zero_iff_of_nonneg nonneg).mp z (x,y) p
  simp [sep,ne] at e
  exact (pos _ p).ne' e

/-- A third distinct split must be the xor of the first two, up to
a global complement on the marked vertices. -/
theorem third (pos : Full S w) (mx : Maximal S w M)
    (lam : laminar S L) (hf : f ∈ L) (hg : g ∈ L) (hh : h ∈ L)
    (opt : ∀ c ∈ L, score S w c = M)
    (root : V) (hr : root ∈ S)
    (nfg : side S root f ≠ side S root g) (ngh : side S root g ≠ side S root h)
    (nfh : side S root f ≠ side S root h) :
    side S root h = side S root (par f g) := by
  have no (a b : V) := no_antipodes (a:=a) (b:=b) pos mx lam hf hg hh (opt f hf) (opt g hg) (opt h hh)
    root hr nfg ngh nfh
  have z := triple_zero pos mx (opt f hf) (opt g hg) (opt h hh) (fun x hx y hy => no x y hx hy)
  ext x
  by_cases hx : x ∈ S
  · have eq := (par_eq (par f g) h x root).mp (constant_of_zero pos z x hx root hr)
    simp only [side,mem_filter]
    simp only [ne_eq,eq]
  simp [side,hx]

/-- The basis can be chosen from the list when there is at least one cut. -/
lemma own_basis (pos : Full S w) (mx : Maximal S w M)
    (lam : laminar S L) (opt : ∀ c ∈ L, score S w c = M)
    (root : V) (hr : root ∈ S) (nonempty : L ≠ []) :
    ∃ f ∈ L, ∃ g ∈ L, ∀ h ∈ L,
      side S root h = side S root f ∨ side S root h = side S root g ∨
      side S root h = side S root (par f g) := by
  by_cases two : ∃ f ∈ L, ∃ g ∈ L, side S root f ≠ side S root g
  · obtain ⟨f,hf,g,hg,fg⟩ := two
    refine ⟨f,hf,g,hg,?_⟩
    intro h hh
    by_cases fh : side S root f = side S root h
    · exact .inl fh.symm
    by_cases gh : side S root g = side S root h
    · exact .inr (.inl gh.symm)
    exact .inr (.inr (third pos mx lam hf hg hh opt root hr fg gh fh))
  cases L with
  | nil => exact False.elim (nonempty rfl)
  | cons f L =>
    refine ⟨f,List.mem_cons_self ..,f,List.mem_cons_self ..,?_⟩
    intro h hh
    exact .inl (Classical.byContradiction fun ne => two ⟨h,hh,f,List.mem_cons_self ..,ne⟩)

theorem basis (pos : Full S w) (mx : Maximal S w M)
    (lam : laminar S L) (opt : ∀ c ∈ L, score S w c = M)
    (root : V) (hr : root ∈ S) :
    ∃ f g : V → Bool, ∀ h ∈ L,
      side S root h = side S root f ∨ side S root h = side S root g ∨
      side S root h = side S root (par f g) := by
  by_cases nil : L = []
  · subst L
    exact ⟨fun _ => false,fun _ => false,by simp⟩
  obtain ⟨f,_,g,_,H⟩ := own_basis pos mx lam opt root hr nil
  exact ⟨f,g,H⟩

theorem at_most_three (pos : Full S w) (mx : Maximal S w M)
    (lam : laminar S L) (opt : ∀ c ∈ L, score S w c = M)
    (root : V) (hr : root ∈ S) :
    (splits S root L).card ≤ 3 := by
  obtain ⟨f,g,H⟩ := basis pos mx lam opt root hr
  let A := side S root f
  let B := side S root g
  let C := side S root (par f g)
  have incl : splits S root L ⊆ {A,B,C} := by
    intro T ht
    obtain ⟨h,hh,rfl⟩ := mem_image.mp ht
    simp only [mem_insert,mem_singleton]
    exact H h (List.mem_toFinset.mp hh)
  have t := card_le_card incl
  have b1 := card_insert_le A ({B,C} : Finset (Finset V))
  have b2 := card_insert_le B ({C} : Finset (Finset V))
  have b3 : ({C}:Finset (Finset V)).card = 1 := card_singleton _
  omega

/-- Equality in the weighted theorem supplies compatible maximum cuts
with at most three distinct unordered terminal bipartitions. Pair
demands are indexed by all ordered distinct pairs. For symmetric
unordered demands, assign half their value to each orientation. -/
theorem equality_three [Fintype V] [Nontrivial V] {G : SimpleGraph V} {k : ℕ}
    (conn : G.Connected) (cap : coverMin G ≤ k)
    (size : 2 ≤ S.card)
    (pos : Full S w) (mx : Maximal S w M)
    (eq : (∑ p ∈ S.offDiag, w p*(G.dist p.1 p.2:ℝ)) =
     3*(∑ p ∈ S.offDiag, w p) + 3*((k-1:ℕ):ℝ)*M) :
    ∃ L, List.length L = k-1 ∧ laminar univ L ∧
      OptimalList G S.offDiag Prod.fst Prod.snd w M L ∧
      ∀ a ∈ S, (splits S a L).card ≤ 3 := by
  have many : S.offDiag.Nonempty := by
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp size
    exact ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,ne⟩⟩
  have p := sum_pos (s:=S.offDiag) (f:=w) pos many
  obtain ⟨L,hl,lam,tight⟩ := (equality_iff conn cap S.offDiag Prod.fst Prod.snd w M
    (fun i hi => (pos i hi).le) (fun _ hi => (mem_offDiag.mp hi).2.2) p mx).mp eq
  have sub : laminar S L := by
    intro f hf g hg
    obtain ⟨i,j,e⟩ := lam f hf g hg
    exact ⟨i,j,fun x _ => e x (mem_univ _)⟩
  exact ⟨L,hl,lam,tight,at_most_three pos mx sub tight.2⟩

#print axioms no_chain
#print axioms triple_zero
#print axioms at_most_three
#print axioms equality_three

/-- Since one of the four possible bit pairs is absent, only three
distinct profiles of the entire list can occur among terminals. -/
theorem three_types (pos : Full S w) (mx : Maximal S w M)
    (lam : laminar S L) (opt : ∀ c ∈ L, score S w c = M)
    (root : V) (hr : root ∈ S) :
    ∃ r : V → Fin 3, ∀ x ∈ S, ∀ y ∈ S,
      (r x = r y ↔ ∀ c ∈ L, c x = c y) := by
  by_cases nil : L = []
  · subst L
    exact ⟨fun _ => 0, by simp⟩
  obtain ⟨f,hf,g,hg,H⟩ := own_basis pos mx lam opt root hr nil
  obtain ⟨i,j,hit⟩ := lam f hf g hg
  let r (x : V) : Fin 3 := if f x = i then 0 else if g x = j then 1 else 2
  refine ⟨r,?_⟩
  intro x hx y hy
  constructor
  · intro eq
    have both : f x = f y ∧ g x = g y := by
      by_cases xi : f x = i
      · have yi : f y = i := by
          by_contra no
          by_cases yj : g y = j <;> simp [r,xi,no,yj] at eq
        exact ⟨xi.trans yi.symm,(hit _ hx xi).trans (hit _ hy yi).symm⟩
      have yi : f y ≠ i := by
        intro e
        by_cases xj : g x = j <;> simp [r,xi,e,xj] at eq
      refine ⟨same_away xi yi,?_⟩
      by_cases xj : g x = j <;> by_cases yj : g y = j
      · exact xj.trans yj.symm
      · simp [r,xi,yi,xj,yj] at eq
      · simp [r,xi,yi,xj,yj] at eq
      · exact same_away xj yj
    intro c hc
    rcases H c hc with e|e|e
    · exact (same_sep root _ hx _ hy e).mpr both.1
    · exact (same_sep root _ hx _ hy e).mpr both.2
    exact (same_sep root _ hx _ hy e).mpr ((par_eq f g x y).mpr (by simp [both]))
  · intro e
    unfold r
    rw [e f hf,e g hg]

lemma steps_zero (L : List (V → Bool)) (x y : V) :
    steps L x y = 0 ↔ ∀ c ∈ L, c x = c y := by
  have nonneg (K : List (V → Bool)) : 0 ≤ steps K x y := by
    induction K with
    | nil => simp [steps]
    | cons c K ih =>
      change 0 ≤ sep c x y + steps K x y
      unfold sep
      split <;> linarith
  induction L with
  | nil => simp [steps]
  | cons c L ih =>
    rw [List.forall_mem_cons]
    change sep c x y + steps L x y = 0 ↔ _
    by_cases d : c x = c y
    · simp [sep,d,ih]
    simp only [sep,ite_eq_right d]
    constructor
    · intro e
      exfalso
      linarith [nonneg L]
    exact fun e => (d e.1).elim

/-- On a full-support equality set, distance three or identity is an
equivalence relation with at most three classes. -/
theorem equality_types [Fintype V] [Nontrivial V] {G : SimpleGraph V} {k : ℕ}
    (conn : G.Connected) (cap : coverMin G ≤ k)
    (size : 2 ≤ S.card)
    (pos : Full S w) (mx : Maximal S w M)
    (eq : (∑ p ∈ S.offDiag, w p*(G.dist p.1 p.2:ℝ)) =
     3*(∑ p ∈ S.offDiag, w p) + 3*((k-1:ℕ):ℝ)*M) :
    ∃ r : V → Fin 3, ∀ x ∈ S, ∀ y ∈ S,
      (r x = r y ↔ x = y ∨ G.dist x y = 3) := by
  obtain ⟨L,_,lam,tight,_⟩ := equality_three conn cap size pos mx eq
  have sub : laminar S L := by
    intro f hf g hg
    obtain ⟨i,j,e⟩ := lam f hf g hg
    exact ⟨i,j,fun x _ => e x (mem_univ _)⟩
  obtain ⟨root,hr⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨r,H⟩ := three_types pos mx sub tight.2 root hr
  refine ⟨r,?_⟩
  intro x hx y hy
  by_cases ne : x=y
  · simp [ne]
  have u : (x,y) ∈ S.offDiag := mem_offDiag.mpr ⟨hx,hy,ne⟩
  have d : (G.dist x y:ℝ) = 3+3*steps L x y := tight.1 (x,y) u (pos _ u)
  rw [H x hx y hy,← steps_zero,or_iff_right ne]
  constructor
  · intro e
    rw [e,mul_zero,add_zero] at d
    exact_mod_cast d
  intro e
  rw [e,Nat.cast_ofNat] at d
  linarith

#print axioms three_types
#print axioms equality_types
end
end Terminals.CutShape
