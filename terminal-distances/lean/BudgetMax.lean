import BudgetPeaks

/-! A second leaf at each terminal port makes the selected set exactly
the set of vertices of maximum degree, without changing its metric. -/
namespace Terminals.STBudget.Double
open Centers SimpleGraph Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open scoped Classical
variable {X : Type}
abbrev Node (m : ℕ) (X : Type) := Sharp.Node m X ⊕ X

def project {m : ℕ} : Node m X → Sharp.Node m X
  | .inl v => v
  | .inr x => Sharp.leaf m x

def graph (m : ℕ) (cut : X → Bool) : SimpleGraph (Node m X) :=
  (Sharp.graph m cut).comap project

def point (m : ℕ) (cut : X → Bool) (x : X) : Node m X :=
  .inl (Sharp.terminalPort m cut x)

theorem inj (m : ℕ) (cut : X → Bool) : Function.Injective (point m cut) :=
  fun _ _ he => Sharp.terminalPort_inj m cut (Sum.inl.inj he)

theorem nontrivial (m : ℕ) (X : Type) : Nontrivial (Node m X) :=
  ⟨⟨.inl (.inl (0,.inl false)), .inl (.inl (0,.inl true)), by simp⟩⟩

def embed (m : ℕ) (cut : X → Bool) : Sharp.graph m cut →g graph m cut where
  toFun := Sum.inl
  map_rel' h := h

theorem dup_adj (m : ℕ) (cut : X → Bool) (x : X) (v : Node m X) :
    (graph m cut).Adj v (.inr x) ↔ v = point m cut x := by
  constructor
  · intro h
    rcases v with (⟨i,(b | (b|y))⟩ | w) | z
    · cases b <;> exact False.elim h
    · exact False.elim h
    · change y=x ∧ i=Sharp.side m (cut y) at h
      obtain ⟨rfl,rfl⟩ := h
      rfl
    · exact False.elim h
    · exact False.elim h
  · rintro rfl
    exact ⟨rfl,rfl⟩

theorem connected (m : ℕ) (cut : X → Bool) : (graph m cut).Connected := by
  let root : Sharp.Node m X := .inl (0,.inl true)
  have old (v : Sharp.Node m X) : (graph m cut).Reachable (.inl root) (.inl v) :=
    ((Sharp.connected m cut).preconnected root v).map (embed m cut)
  rw [connected_iff_exists_forall_reachable]
  refine ⟨.inl root,?_⟩
  rintro (v|x)
  · exact old v
  · exact (old _).trans ((dup_adj m cut x _).mpr rfl).reachable

theorem dist_point (m : ℕ) (cut : X → Bool) (x y : X) (hne : x ≠ y) :
    (graph m cut).dist (point m cut x) (point m cut y) =
      1 + 3*m*(if cut x = cut y then 0 else 1) := by
  rw [← Sharp.port_distance m cut x y hne]
  refine le_antisymm ?_ ?_
  · exact (embed m cut).dist_le ((Sharp.connected m cut).preconnected _ _)
  · exact (Hom.comap project (Sharp.graph m cut)).dist_le
      ((connected m cut).preconnected (point m cut x) (point m cut y))

variable [Fintype X]

theorem order_upper (m : ℕ) (cut : X → Bool) :
    bipartiteOrder (graph m cut) ≤ (m+1)*2 + Fintype.card (Sharp.Outer m X) + Fintype.card X := by
  unfold bipartiteOrder
  apply csSup_le
  · refine ⟨0, ∅, ?_, rfl⟩
    exact ⟨Coloring.mk (fun _ => (0 : Fin 2)) (fun {u _} _ =>
      False.elim (Finset.notMem_empty u.val u.property))⟩
  rintro n ⟨S, ⟨c⟩, rfl⟩
  let code (v : Node m X) (b : Fin 2) : ((Sharp.Row m × Fin 2) ⊕ Sharp.Outer m X) ⊕ X :=
    v.elim (fun a => .inl (Sharp.code a b)) Sum.inr
  have hh (u v : Node m X) (a b : Fin 2) (he : code u a = code v b) :
      u=v ∨ ((graph m cut).Adj u v ∧ a=b) := by
    rcases u with u|x <;> rcases v with v|y
    · rcases Sharp.code_eq cut (Sum.inl.inj he) with e|e
      · exact Or.inl (congrArg Sum.inl e)
      · exact Or.inr e
    · simp [code] at he
    · simp [code] at he
    · exact Or.inl (congrArg Sum.inr (Sum.inr.inj he))
  let f (z : S) := code z.val (c z)
  have hinj : Function.Injective f := by
    intro u v he
    rcases hh u.val v.val (c u) (c v) he with h|⟨ha,hc⟩
    · exact Subtype.ext h
    · exact False.elim (c.valid ha hc)
  have h := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_coe, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin,Fintype.card_fin] at h
  exact h

theorem indep_lower (m : ℕ) (cut : X → Bool) :
    m+1 + Fintype.card (Sharp.Outer m X) + Fintype.card X ≤ (graph m cut).indepNum := by
  let f : ((Sharp.Row m ⊕ Sharp.Outer m X) ⊕ X) → Node m X := Sum.map Sharp.independentCode id
  have hinj : Function.Injective f := by
    rintro ((i|u)|x) ((j|v)|y) <;> simp [f,Sharp.independentCode]
  let S := univ.image f
  have hS : (graph m cut).IsIndepSet (↑S : Set (Node m X)) := by
    intro x hx y hy hxy hadj
    obtain ⟨u, _, rfl⟩ := mem_image.mp hx
    obtain ⟨v, _, rfl⟩ := mem_image.mp hy
    rcases u with (i | w)|a <;> rcases v with (j | z)|b
    · have h : i = j := hadj.1
      subst j
      exact hxy rfl
    all_goals exact hadj
  have hs := hS.card_le_indepNum
  unfold S at hs
  rw [card_image_of_injective _ hinj,card_univ,Fintype.card_sum,Fintype.card_sum,Fintype.card_fin] at hs
  exact hs
/-- Each cover contains at least one of the two unused vertices in each clique.
Choosing one per clique gives independent witnesses even for empty X. -/
theorem cover_lower (m : ℕ) (cut : X → Bool) :
    m+1 ≤ coverMin (graph m cut) := by
  classical
  obtain ⟨C, hc, hmin⟩ := exists_min_cover (graph m cut)
  let spare (i : Sharp.Row m) (b : Bool) : Node m X := .inl (.inl (i,.inr (.inl b)))
  have hex (i : Sharp.Row m) : ∃ b, spare i b ∈ C := by
    have ha : (graph m cut).Adj (spare i false) (spare i true) := ⟨rfl, by simp⟩
    rcases hc ha with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  let f (i : Sharp.Row m) := spare i (hex i).choose
  have hinj : Function.Injective f := by
    intro i j h
    have he := Sum.inl.inj (Sum.inl.inj h)
    exact congrArg (fun q : Sharp.Row m × Sharp.Port X => q.1) he
  let S := Finset.univ.image f
  have hsub : (↑S : Set (Node m X)) ⊆ C := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (hex i).choose_spec
  have hfree : (graph m cut).IsIndepSet S := by
    intro x hx y hy hxy hadj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact hxy (congrArg f hadj.1)
  have h := (card_le_induced hsub hfree).trans hmin.le
  unfold S at h
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at h
  exact h

theorem parameters (m : ℕ) (cut : X → Bool) :
    coverMin (graph m cut) = m+1 ∧
      bipartiteOrder (graph m cut) - (graph m cut).indepNum = m+1 := by
  have h1 := cover_lower m cut
  have h2 := coverMin_le_gap (graph m cut)
  have h3 := order_upper m cut
  have h4 := indep_lower m cut
  omega

def old (m : ℕ) (X : Type) : Sharp.Node m X ↪ Node m X :=
  ⟨Sum.inl,fun _ _ => Sum.inl.inj⟩

theorem point_degree (m : ℕ) (cut : X → Bool) (x : X) :
    (graph m cut).degree (point m cut x) = Fintype.card (Sharp.Port X) + 1 := by
  let T := (Sharp.graph m cut).neighborFinset (Sharp.terminalPort m cut x)
  have he : (graph m cut).neighborFinset (point m cut x) =
      insert (.inr x) (T.map (old m X)) := by
    ext v
    rcases v with v|y
    · rw [mem_insert,or_iff_right (by simp)]
      refine Iff.trans ?_ (mem_map' (old m X) (s:=T) (a:=v)).symm
      unfold T
      rw [mem_neighborFinset,mem_neighborFinset]
      rfl
    · simp [old,dup_adj, (inj m cut).eq_iff,eq_comm]
  rw [← card_neighborFinset_eq_degree,he,card_insert_of_notMem (by simp [old]),card_map]
  exact congrArg (· + 1) (Sharp.port_degree m cut x)

theorem other_degree (m : ℕ) (cut : X → Bool) (u : Node m X)
    (hu : ∀ x, u ≠ point m cut x) :
    (graph m cut).degree u ≤ Fintype.card (Sharp.Port X) := by
  rcases u with v|x
  · have he : (graph m cut).neighborFinset (.inl v) =
        ((Sharp.graph m cut).neighborFinset v).map (old m X) := by
      ext z
      rcases z with w|y
      · refine Iff.trans ?_ (mem_map' (old m X) (s:=(Sharp.graph m cut).neighborFinset v) (a:=w)).symm
        rw [mem_neighborFinset,mem_neighborFinset]
        rfl
      · simp [old,dup_adj,hu]
    rw [← card_neighborFinset_eq_degree,he,card_map,card_neighborFinset_eq_degree]
    exact Sharp.degree_bound m cut v
  · have he : (graph m cut).neighborFinset (.inr x) = {point m cut x} := by
      ext z
      rw [mem_neighborFinset,adj_comm,dup_adj,mem_singleton]
    rw [← card_neighborFinset_eq_degree,he,card_singleton]
    exact Fintype.card_pos

theorem global_iff (m : ℕ) (cut : X → Bool) [Nonempty X] (u : Node m X) :
    (graph m cut).degree u = (graph m cut).maxDegree ↔ ∃ x, u = point m cut x := by
  constructor
  · intro h
    by_contra hn
    have low := other_degree m cut u (fun x he => hn ⟨x,he⟩)
    let x := Classical.arbitrary X
    have high := (graph m cut).degree_le_maxDegree (point m cut x)
    rw [point_degree] at high
    omega
  · rintro ⟨x,rfl⟩
    refine le_antisymm (degree_le_maxDegree _ _) ?_
    rw [point_degree]
    apply maxDegree_le_of_forall_degree_le
    intro v
    by_cases h : ∃ y, v = point m cut y
    · obtain ⟨y,rfl⟩ := h
      rw [point_degree]
    exact (other_degree m cut v (fun y he => h ⟨y,he⟩)).trans (Nat.le_succ _)


/-- The union of the row cliques is a minimum cover and contains every selected port. -/
def core (m : ℕ) (X : Type) : Set (Node m X) :=
  {u | ∃ q : Sharp.Row m × Sharp.Port X, u = .inl (.inl q)}

omit [Fintype X] in
theorem core_cover (m : ℕ) (cut : X → Bool) : (graph m cut).IsVertexCover (core m X) := by
  rintro (q|x) (r|y) h
  · rcases q with q|u
    · exact Or.inl ⟨q,rfl⟩
    rcases r with r|v
    · exact Or.inr ⟨r,rfl⟩
    exact False.elim h
  · rcases q with q|u
    · exact Or.inl ⟨q,rfl⟩
    exact False.elim h
  · rcases r with r|v
    · exact Or.inr ⟨r,rfl⟩
    exact False.elim h
  · exact False.elim h

theorem core_order (m : ℕ) (cut : X → Bool) :
    ((graph m cut).induce (core m X)).indepNum = m+1 := by
  refine le_antisymm ?_ ((parameters m cut).1.ge.trans (coverMin_le_induced (core_cover m cut)))
  obtain ⟨T,sub,ind,card⟩ := exists_independent_in (graph m cut) (core m X)
  let row : Node m X → Sharp.Row m
    | .inl (.inl q) => q.1
    | _ => 0
  have inj : Function.Injective (fun u : T => row u.val) := by
    rintro ⟨u,hu⟩ ⟨v,hv⟩ e
    obtain ⟨q,rfl⟩ := sub hu
    obtain ⟨r,rfl⟩ := sub hv
    apply Subtype.ext
    by_contra ne
    exact ind hu hv ne ⟨e,fun eq => ne (by simp [eq])⟩
  have h := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_coe,Fintype.card_fin,card] at h
  exact h

#print axioms core_order
#print axioms dist_point
#print axioms parameters
#print axioms global_iff
end
end Terminals.STBudget.Double

namespace Terminals.STBudget
open Centers SimpleGraph TerminalLaw Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open scoped Classical

/-- All global maxima, without extra ties, for every k ≥ 2 and m ≥ 0. -/
theorem sharp_maximum_average (m k : ℕ) (hk : 2 ≤ k) :
    ∃ V : Type, ∃ G : SimpleGraph V, ∃ (_ : Fintype V) (_ : DecidableRel G.Adj),
    Nontrivial V ∧ G.Connected ∧
    coverMin G = m+1 ∧ bipartiteOrder G - G.indepNum = m+1 ∧
    ∃ S : Finset V, S.card = k ∧
      (∀ x, x ∈ S ↔ G.degree x = G.maxDegree) ∧
      (∀ x ∈ S, IsPeak G x) ∧
      (∃ C : Set V, G.IsVertexCover C ∧ (G.induce C).indepNum = m+1 ∧ (↑S : Set V) ⊆ C) ∧
      terminalAverage G S = 1 + 3*(m:ℝ)*balancedFactor k := by
  let T := (univ : Finset (Fin k))
  have ht : T.card = k := by simp [T]
  let _ : Nonempty (Fin k) := ⟨⟨0,by omega⟩⟩
  obtain ⟨L,hcut⟩ := balanced_cut T
  let e : Fin k ↪ Double.Node m (Fin k) := ⟨Double.point m L,Double.inj m L⟩
  let G := Double.graph m L
  have P := Double.parameters m L
  have allMax (x : Double.Node m (Fin k)) : x ∈ T.map e ↔ G.degree x = G.maxDegree := by
    rw [Double.global_iff]
    simp [T,e,eq_comm]
  refine ⟨Double.Node m (Fin k),G,inferInstance,inferInstance,
    Double.nontrivial m (Fin k),Double.connected m L,P.1,P.2,
    T.map e,(card_map e).trans ht,allMax,?_,?_,?_⟩
  · intro x hx y _
    rw [(allMax x).mp hx]
    exact G.degree_le_maxDegree y
  · refine ⟨Double.core m (Fin k),Double.core_cover m L,Double.core_order m L,?_⟩
    intro x hx
    obtain ⟨a,_,rfl⟩ := mem_map.mp hx
    exact ⟨_,rfl⟩
  have h := exact_peak_average m T (by omega) L G e (Double.dist_point m L) hcut
  rwa [ht] at h

#print axioms sharp_maximum_average
end
end Terminals.STBudget
