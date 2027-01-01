import Centers
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-! Cover parameters for the center construction. The order of the largest
induced bipartite graph uses the same natural-number definition as PeakBase,
kept here in a separate namespace so no external project files are required. -/

namespace Centers

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {C : Set V} {J : Finset V}

/-- Maximum order of an induced bipartite subgraph. -/
noncomputable def bipartiteOrder (G : SimpleGraph V) : ℕ :=
  sSup { n | ∃ s : Finset V, (G.induce s).IsBipartite ∧ s.card = n }

/-- Minimum independence number among subgraphs induced by vertex covers. -/
noncomputable def coverMin (G : SimpleGraph V) : ℕ :=
  sInf { n | ∃ C : Set V, G.IsVertexCover C ∧ (G.induce C).indepNum = n }

theorem exists_min_cover (G : SimpleGraph V) :
    ∃ C : Set V, G.IsVertexCover C ∧ (G.induce C).indepNum = coverMin G := by
  let sizes := { n | ∃ C : Set V, G.IsVertexCover C ∧ (G.induce C).indepNum = n }
  have hn : sizes.Nonempty := ⟨_, Set.univ, G.isVertexCover_univ, rfl⟩
  exact Nat.sInf_mem hn

theorem coverMin_le_induced (hc : G.IsVertexCover C) :
    coverMin G ≤ (G.induce C).indepNum := by
  unfold coverMin
  exact csInf_le (OrderBot.bddBelow _) ⟨C, hc, rfl⟩

/-- The order bound that applies to any independent family in a fixed cover. -/
theorem card_le_induced [Finite V] (hJ : (↑J : Set V) ⊆ C) (hfree : G.IsIndepSet J) :
    J.card ≤ (G.induce C).indepNum := by
  classical
  let f : (↑J : Set V) ↪ C :=
    ⟨fun j => ⟨j.val, hJ j.property⟩, fun _ _ h => Subtype.ext (congrArg (fun x : C => (x : V)) h)⟩
  let K := J.attach.map f
  have hK : (G.induce C).IsIndepSet (↑K : Set C) := by
    intro x hx y hy hxy hadj
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hy
    exact hfree i.property j.property (fun e => hxy (congrArg f (Subtype.ext e))) hadj
  have hk := hK.card_le_indepNum
  simpa [K] using hk

/-- An induced independence number is attained by a subset of the original vertex type. -/
theorem exists_independent_in (G : SimpleGraph V) (C : Set V) :
    ∃ T : Finset V, (↑T : Set V) ⊆ C ∧ G.IsIndepSet T ∧ T.card = (G.induce C).indepNum := by
  obtain ⟨L, hL⟩ := (G.induce C).exists_isNIndepSet_indepNum
  let f : C ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨L.map f, ?_, ?_, by rw [Finset.card_map, hL.card_eq]⟩
  · intro x hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hx
    exact v.property
  · intro x hx y hy hxy hadj
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
    exact hL.isIndepSet hu hv (fun he => hxy (congrArg f he)) hadj

/-- The two independent classes color their union with two colors. -/
theorem add_card_le_bipartiteOrder [Finite V] {I : Finset V} (hd : Disjoint I J)
    (hI : G.IsIndepSet I) (hJ : G.IsIndepSet J) :
    I.card + J.card ≤ bipartiteOrder G := by
  classical
  let _ := Fintype.ofFinite V
  unfold bipartiteOrder
  apply le_csSup
  · refine ⟨Fintype.card V, ?_⟩
    rintro n ⟨T, _, rfl⟩
    exact T.card_le_univ
  · refine ⟨I ∪ J, ?_, Finset.card_union_of_disjoint hd⟩
    refine ⟨Coloring.mk (fun v => if v.val ∈ I then (0 : Fin 2) else 1) ?_⟩
    intro u v huv
    have hu : u.val ∈ I ∪ J := u.property
    have hv : v.val ∈ I ∪ J := v.property
    have ha : G.Adj u.val v.val := huv
    by_cases h : u.val ∈ I <;> by_cases k : v.val ∈ I
    · exact False.elim (hI h k ha.ne ha)
    · simp [h, k]
    · simp [h, k]
    · exact False.elim (hJ ((Finset.mem_union.mp hu).resolve_left h)
        ((Finset.mem_union.mp hv).resolve_left k) ha.ne ha)

/-- For the complement of any maximum independent set, the independence
number inside the cover is at most the bipartite order minus α. -/
theorem induced_compl_le_gap [Finite V] {I : Finset V}
    (hi : G.IsIndepSet I) (hsize : I.card = G.indepNum) :
    (G.induce (↑I : Set V)ᶜ).indepNum ≤ bipartiteOrder G - G.indepNum := by
  obtain ⟨T, hT, hfree, hcard⟩ := exists_independent_in G (↑I : Set V)ᶜ
  have hd : Disjoint I T := Finset.disjoint_right.mpr (fun _ ht => hT ht)
  have h := add_card_le_bipartiteOrder hd hi hfree
  omega

theorem coverMin_le_gap [Finite V] (G : SimpleGraph V) :
    coverMin G ≤ bipartiteOrder G - G.indepNum := by
  obtain ⟨I, hi⟩ := G.exists_isNIndepSet_indepNum
  exact (coverMin_le_induced (isVertexCover_compl.mpr hi.isIndepSet)).trans
    (induced_compl_le_gap hi.isIndepSet hi.card_eq)

#print axioms card_le_induced
#print axioms exists_min_cover
#print axioms coverMin_le_gap
end Centers
