module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases

/- Local-degree extension of the earlier AlpLab WOW II 23 solution.
Use this file as a standalone replacement for the first module. -/
@[expose] public section

namespace SimpleGraph

set_option maxHeartbeats 1800000

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `largestInducedBipartiteSubgraphSize G` is the size of a largest induced
bipartite subgraph of `G`. -/
noncomputable def largestInducedBipartiteSubgraphSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n }

/-- `b G` is the number of vertices of a largest induced bipartite subgraph of `G`.
Returned as a real number. -/
noncomputable def b (G : SimpleGraph α) : ℝ :=
  (largestInducedBipartiteSubgraphSize G : ℝ)

/-- Average distance between distinct vertices in a vertex set `S`. -/
noncomputable def distAvgSet (G : SimpleGraph α) (S : Set α) : ℝ :=
  open scoped Classical in
  let pairs := (S.toFinset ×ˢ S.toFinset).filter (fun p => p.1 ≠ p.2)
  if pairs.Nonempty then
    (∑ p ∈ pairs, (G.dist p.1 p.2 : ℝ)) / (pairs.card : ℝ)
  else 0

/-- The union of two disjoint independent sets induces a bipartite subgraph. -/
theorem largestInducedBipartiteSubgraphSize_ge_add_indep (G : SimpleGraph α)
    {I J : Finset α} (hdisj : Disjoint I J)
    (hI : G.IsIndepSet (I : Set α)) (hJ : G.IsIndepSet (J : Set α)) :
    I.card + J.card ≤ largestInducedBipartiteSubgraphSize G := by
  unfold largestInducedBipartiteSubgraphSize
  apply le_csSup
  · exact ⟨Fintype.card α, fun n ⟨s, _, hs⟩ => hs ▸ s.card_le_univ⟩
  · refine ⟨I ∪ J, ?_, Finset.card_union_of_disjoint hdisj⟩
    refine ⟨Coloring.mk (fun v => if v.1 ∈ I then (0 : Fin 2) else 1) ?_⟩
    intro u v huv
    have hu : u.1 ∈ I ∪ J := Finset.mem_coe.mp u.2
    have hv : v.1 ∈ I ∪ J := Finset.mem_coe.mp v.2
    by_cases huI : u.1 ∈ I <;> by_cases hvI : v.1 ∈ I
    · exfalso
      exact hI (Finset.mem_coe.mpr huI) (Finset.mem_coe.mpr hvI) (G.ne_of_adj huv) huv
    · simp [huI, hvI]
    · simp [huI, hvI]
    · exfalso
      have huJ : u.1 ∈ J := (Finset.mem_union.mp hu).resolve_left huI
      have hvJ : v.1 ∈ J := (Finset.mem_union.mp hv).resolve_left hvI
      exact hJ (Finset.mem_coe.mpr huJ) (Finset.mem_coe.mpr hvJ) (G.ne_of_adj huv) huv

omit [DecidableEq α] in
/-- Every finite simple graph attains its independence number on some `Finset α`. -/
lemma exists_max_indepSet (G : SimpleGraph α) :
    ∃ I : Finset α, G.IsIndepSet (I : Set α) ∧ I.card = G.indepNum := by
  have hne : ({n | ∃ s : Finset α, G.IsNIndepSet n s} : Set ℕ).Nonempty :=
    ⟨0, ∅, ⟨by intro u hu; exact False.elim (Finset.notMem_empty u (Finset.mem_coe.mp hu)), rfl⟩⟩
  have hbdd : BddAbove ({n | ∃ s : Finset α, G.IsNIndepSet n s} : Set ℕ) :=
    ⟨Fintype.card α, fun n ⟨s, hs⟩ => hs.card_eq ▸ s.card_le_univ⟩
  obtain ⟨I, hI⟩ := Nat.sSup_mem hne hbdd
  exact ⟨I, hI.isIndepSet, hI.card_eq⟩

/-- In particular, `G.indepNum ≤ largestInducedBipartiteSubgraphSize G`. -/
theorem indepNum_le_largestInducedBipartiteSubgraphSize (G : SimpleGraph α) :
    G.indepNum ≤ largestInducedBipartiteSubgraphSize G := by
  obtain ⟨I, hI_ind, hI_card⟩ := exists_max_indepSet G
  have hle := largestInducedBipartiteSubgraphSize_ge_add_indep G (I := I) (J := ∅)
    (Finset.disjoint_empty_right I) hI_ind
    (fun u hu => False.elim (Finset.notMem_empty u (Finset.mem_coe.mp hu)))
  simpa [hI_card] using hle

/-- Every family of `k` pairwise disjoint triangles forces at least `k` vertices outside
any induced bipartite subgraph. -/
theorem largestInducedBipartiteSubgraphSize_le_sub_disjoint_triangles (G : SimpleGraph α)
    {k : ℕ} (T : Fin k → Finset α)
    (hdisj : Pairwise fun i j => Disjoint (T i) (T j))
    (htri : ∀ i, G.IsNClique 3 (T i)) :
    largestInducedBipartiteSubgraphSize G + k ≤ Fintype.card α := by
  unfold largestInducedBipartiteSubgraphSize
  have hle : sSup { n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n } ≤ Fintype.card α - k := by
    apply csSup_le
    · refine ⟨0, ∅, ?_, rfl⟩
      exact ⟨Coloring.mk (fun _ => 0) (fun {u _} _ =>
        False.elim (Finset.notMem_empty u.1 (Finset.mem_coe.mp u.2)))⟩
    · rintro n ⟨s, hb, rfl⟩
      have hex : ∀ i : Fin k, ∃ v ∈ T i, v ∉ s := by
        intro i
        by_contra hall
        have hsub : ∀ v ∈ T i, v ∈ s := fun v hv =>
          Classical.byContradiction fun hns => hall ⟨v, hv, hns⟩
        have hcard3 : (T i).card = 3 := (htri i).card_eq
        obtain ⟨x, y, z, hxy, hxz, hyz, hTi⟩ := Finset.card_eq_three.mp hcard3
        have hxT : x ∈ T i := by simp [hTi]
        have hyT : y ∈ T i := by simp [hTi]
        have hzT : z ∈ T i := by simp [hTi]
        have hxs : x ∈ s := hsub x hxT
        have hys : y ∈ s := hsub y hyT
        have hzs : z ∈ s := hsub z hzT
        have hclique := (htri i).isClique
        have hxyA : G.Adj x y := hclique (Finset.mem_coe.mpr hxT) (Finset.mem_coe.mpr hyT) hxy
        have hyzA : G.Adj y z := hclique (Finset.mem_coe.mpr hyT) (Finset.mem_coe.mpr hzT) hyz
        have hxzA : G.Adj x z := hclique (Finset.mem_coe.mpr hxT) (Finset.mem_coe.mpr hzT) hxz
        obtain ⟨c⟩ := hb
        have c1 : c ⟨x, hxs⟩ ≠ c ⟨y, hys⟩ := c.valid hxyA
        have c2 : c ⟨y, hys⟩ ≠ c ⟨z, hzs⟩ := c.valid hyzA
        have c3 : c ⟨x, hxs⟩ ≠ c ⟨z, hzs⟩ := c.valid hxzA
        omega
      let f : Fin k → α := fun i => Classical.choose (hex i)
      have hfT : ∀ i, f i ∈ T i := fun i => (Classical.choose_spec (hex i)).1
      have hfs : ∀ i, f i ∉ s := fun i => (Classical.choose_spec (hex i)).2
      have hfinj : Function.Injective f := by
        intro i j hij
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj hne) (hfT i) (hij ▸ hfT j)
      let W : Finset α := Finset.univ.image f
      have hWcard : W.card = k := by
        rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
      have hWdisj : Disjoint s W := by
        rw [Finset.disjoint_right]
        intro v hv
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
        exact hfs i
      have hsum : s.card + k ≤ Fintype.card α := by
        calc s.card + k = s.card + W.card := by rw [hWcard]
          _ = (s ∪ W).card := (Finset.card_union_of_disjoint hWdisj).symm
          _ ≤ Fintype.card α := (s ∪ W).card_le_univ
      omega
  have hk : k ≤ Fintype.card α := by
    have hsub : (Finset.univ.biUnion T).card ≤ Fintype.card α := Finset.card_le_univ _
    have hbi : (Finset.univ.biUnion T).card = ∑ i : Fin k, (T i).card := by
      apply Finset.card_biUnion
      intro i _ j _ hij
      exact hdisj hij
    have h3 : ∑ i : Fin k, (T i).card = 3 * k := by
      simp [fun i => (htri i).card_eq, mul_comm]
    omega
  omega

/-- Tail path-packing lemma: on `{0, ..., n}`, if no two consecutive integers satisfy `P`,
there is a non-consecutive subset `S ⊆ {0, ..., n}` avoiding `P` with `n ≤ 3 * S.card`. -/
lemma exists_indep_avoiding_nat (P : ℕ → Prop) [DecidablePred P]
    (hno : ∀ i, ¬ (P i ∧ P (i + 1))) :
    ∀ n : ℕ, ∃ S : Finset ℕ,
      (∀ i ∈ S, i ≤ n) ∧
      (∀ i ∈ S, ¬ P i) ∧
      (∀ i ∈ S, ∀ j ∈ S, i + 1 ≠ j) ∧
      n ≤ 3 * S.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      exact ⟨∅, by simp, by simp, by simp, by simp⟩
    | 1 =>
      by_cases h0 : P 0
      · have h1 : ¬ P 1 := fun h => hno 0 ⟨h0, h⟩
        exact ⟨{1}, by simp, by simp [h1], by simp, by decide⟩
      · exact ⟨{0}, by simp, by simp [h0], by simp, by decide⟩
    | 2 =>
      by_cases h0 : P 0
      · have h1 : ¬ P 1 := fun h => hno 0 ⟨h0, h⟩
        exact ⟨{1}, by simp, by simp [h1], by simp, by decide⟩
      · exact ⟨{0}, by simp, by simp [h0], by simp, by decide⟩
    | m + 3 =>
      by_cases hm : P (m + 3)
      · have hm2 : ¬ P (m + 2) := fun h => hno (m + 2) ⟨h, hm⟩
        obtain ⟨S', hle, havoid, hnonadj, hcard⟩ := ih m (by omega)
        have hnotmem : m + 2 ∉ S' := fun h => by have := hle _ h; omega
        refine ⟨insert (m + 2) S', ?_, ?_, ?_, ?_⟩
        · intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · omega
          · have := hle i hi'; omega
        · intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · exact hm2
          · exact havoid i hi'
        · intro i hi j hj
          rcases Finset.mem_insert.mp hi with rfl | hi' <;>
          rcases Finset.mem_insert.mp hj with rfl | hj'
          · omega
          · have := hle j hj'; omega
          · have := hle i hi'; omega
          · exact hnonadj i hi' j hj'
        · rw [Finset.card_insert_of_notMem hnotmem]
          omega
      · obtain ⟨S', hle, havoid, hnonadj, hcard⟩ := ih (m + 1) (by omega)
        have hnotmem : m + 3 ∉ S' := fun h => by have := hle _ h; omega
        refine ⟨insert (m + 3) S', ?_, ?_, ?_, ?_⟩
        · intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · omega
          · have := hle i hi'; omega
        · intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · exact hm
          · exact havoid i hi'
        · intro i hi j hj
          rcases Finset.mem_insert.mp hi with rfl | hi' <;>
          rcases Finset.mem_insert.mp hj with rfl | hj'
          · omega
          · have := hle j hj'; omega
          · have := hle i hi'; omega
          · exact hnonadj i hi' j hj'
        · rw [Finset.card_insert_of_notMem hnotmem]
          omega

/-- Strengthened endpoint-avoiding path-packing lemma: on `{0, ..., d}` (`d ≥ 2`), if `¬ P 0`,
`¬ P d`, and no two consecutive integers satisfy `P`, then there is a non-consecutive subset
`S ⊆ {0, ..., d}` avoiding `P` with `d + 2 ≤ 3 * S.card`. -/
lemma exists_indep_avoiding_endpoints_nat :
    ∀ d : ℕ, 2 ≤ d →
    ∀ (P : ℕ → Prop) [DecidablePred P],
      (∀ i, ¬ (P i ∧ P (i + 1))) → ¬ P 0 → ¬ P d →
      ∃ S : Finset ℕ,
        (∀ i ∈ S, i ≤ d) ∧
        (∀ i ∈ S, ¬ P i) ∧
        (∀ i ∈ S, ∀ j ∈ S, i + 1 ≠ j) ∧
        d + 2 ≤ 3 * S.card := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd P _ hno h0 hdP
    match d with
    | 0 | 1 => omega
    | 2 =>
      refine ⟨{0, 2}, ?_, ?_, ?_, ?_⟩
      · intro i hi; simp at hi; rcases hi with rfl | rfl <;> omega
      · intro i hi; simp at hi; rcases hi with rfl | rfl <;> assumption
      · intro i hi j hj; simp at hi hj; rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> omega
      · decide
    | 3 =>
      refine ⟨{0, 3}, ?_, ?_, ?_, ?_⟩
      · intro i hi; simp at hi; rcases hi with rfl | rfl <;> omega
      · intro i hi; simp at hi; rcases hi with rfl | rfl <;> assumption
      · intro i hi j hj; simp at hi hj; rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> omega
      · decide
    | 4 =>
      refine ⟨{0, 4}, ?_, ?_, ?_, ?_⟩
      · intro i hi; simp at hi; rcases hi with rfl | rfl <;> omega
      · intro i hi; simp at hi; rcases hi with rfl | rfl <;> assumption
      · intro i hi j hj; simp at hi hj; rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> omega
      · decide
    | m + 5 =>
      by_cases h2 : P 2
      · have h3 : ¬ P 3 := fun h => hno 2 ⟨h2, h⟩
        let P' : ℕ → Prop := fun i => P (i + 3)
        have hno' : ∀ i, ¬ (P' i ∧ P' (i + 1)) := fun i ⟨a, b⟩ => hno (i + 3) ⟨a, by simpa [P', Nat.add_assoc] using b⟩
        obtain ⟨S', hle', havoid', hnonadj', hcard'⟩ :=
          ih (m + 2) (by omega) (by omega) P' hno' h3 (by simpa [P', Nat.add_assoc] using hdP)
        let T : Finset ℕ := S'.image (· + 3)
        have h0T : 0 ∉ T := by
          intro h; obtain ⟨x, _, hx⟩ := Finset.mem_image.mp h; omega
        have hTcard : T.card = S'.card :=
          Finset.card_image_of_injective S' (fun a b hab => by omega)
        refine ⟨insert 0 T, ?_, ?_, ?_, ?_⟩
        · intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · omega
          · obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hi'
            have := hle' x hxS; omega
        · intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · exact h0
          · obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hi'
            exact havoid' x hxS
        · intro i hi j hj
          rcases Finset.mem_insert.mp hi with rfl | hi' <;>
          rcases Finset.mem_insert.mp hj with rfl | hj'
          · omega
          · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hj'; omega
          · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hi'; omega
          · obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hi'
            obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp hj'
            have := hnonadj' x hxS y hyS; omega
        · rw [Finset.card_insert_of_notMem h0T, hTcard]; omega
      · let P' : ℕ → Prop := fun i => P (i + 2)
        have hno' : ∀ i, ¬ (P' i ∧ P' (i + 1)) := fun i ⟨a, b⟩ => hno (i + 2) ⟨a, by simpa [P', Nat.add_assoc] using b⟩
        obtain ⟨S', hle', havoid', hnonadj', hcard'⟩ :=
          ih (m + 3) (by omega) (by omega) P' hno' h2 (by simpa [P', Nat.add_assoc] using hdP)
        let T : Finset ℕ := S'.image (· + 2)
        have h0T : 0 ∉ T := by
          intro h; obtain ⟨x, _, hx⟩ := Finset.mem_image.mp h; omega
        have hTcard : T.card = S'.card :=
          Finset.card_image_of_injective S' (fun a b hab => by omega)
        refine ⟨insert 0 T, ?_, ?_, ?_, ?_⟩
        · intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · omega
          · obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hi'
            have := hle' x hxS; omega
        · intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · exact h0
          · obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hi'
            exact havoid' x hxS
        · intro i hi j hj
          rcases Finset.mem_insert.mp hi with rfl | hi' <;>
          rcases Finset.mem_insert.mp hj with rfl | hj'
          · omega
          · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hj'; omega
          · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hi'; omega
          · obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hi'
            obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp hj'
            have := hnonadj' x hxS y hyS; omega
        · rw [Finset.card_insert_of_notMem h0T, hTcard]; omega

omit [Fintype α] [DecidableEq α] in
lemma walk_split_exists {G : SimpleGraph α} {u v : α} (p : G.Walk u v) :
    ∀ i ≤ p.length,
      (∃ p₁ : G.Walk u (p.getVert i), p₁.length = i) ∧
      (∃ p₂ : G.Walk (p.getVert i) v, p₂.length = p.length - i) := by
  induction p with
  | nil =>
    intro i hi
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    exact ⟨⟨.nil, rfl⟩, ⟨.nil, rfl⟩⟩
  | @cons a b c hab q ih =>
    intro i hi
    cases i with
    | zero =>
      exact ⟨⟨.nil, rfl⟩, ⟨.cons hab q, by rw [Nat.sub_zero]; rfl⟩⟩
    | succ k =>
      have hk : k ≤ q.length := by simpa [Walk.length_cons] using hi
      obtain ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩ := ih k hk
      refine ⟨⟨.cons hab q₁, by simp [Walk.length_cons, hq₁]⟩, ⟨q₂, ?_⟩⟩
      simp [Walk.length_cons, hq₂]

omit [Fintype α] [DecidableEq α] in
lemma dist_getVert_eq_of_shortest {G : SimpleGraph α} {u v : α} (p : G.Walk u v)
    (hp : p.length = G.dist u v) {i : ℕ} (hi : i ≤ p.length) :
    G.dist u (p.getVert i) = i := by
  obtain ⟨⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩⟩ := walk_split_exists p i hi
  have h1 : G.dist u (p.getVert i) ≤ i := le_trans (G.dist_le p₁) (le_of_eq hp₁)
  have h2 : G.dist (p.getVert i) v ≤ p.length - i := le_trans (G.dist_le p₂) (le_of_eq hp₂)
  have htri : G.dist u v ≤ G.dist u (p.getVert i) + G.dist (p.getVert i) v := by
    obtain ⟨q₁, hq₁⟩ := p₁.reachable.exists_walk_length_eq_dist
    obtain ⟨q₂, hq₂⟩ := p₂.reachable.exists_walk_length_eq_dist
    have := G.dist_le (q₁.append q₂)
    rw [Walk.length_append, hq₁, hq₂] at this
    exact this
  omega

omit [Fintype α] [DecidableEq α] in
lemma dist_le_succ_of_adj {G : SimpleGraph α} {u x y : α}
    (hr : G.Reachable u x) (hadj : G.Adj x y) :
    G.dist u y ≤ G.dist u x + 1 := by
  obtain ⟨q, hq⟩ := hr.exists_walk_length_eq_dist
  have := G.dist_le (q.append (.cons hadj .nil))
  rw [Walk.length_append, hq] at this
  simpa using this

/-- Helper for Case 3: if `u` is a local degree maximum, `u ∈ I` (a maximum independent set), and
`G.dist u v ≥ 2`, then neighborhood expansion at `p.getVert 1` yields
`G.dist u v + 3 ≤ 3 * (largestInducedBipartiteSubgraphSize G - G.indepNum)`. -/
theorem dist_add_three_of_local_peak_in_indep (G : SimpleGraph α) [DecidableRel G.Adj]
    (hconn : G.Connected) {u v : α} (hdu : ∀ w, G.Adj u w → G.degree w ≤ G.degree u) (hd2 : 2 ≤ G.dist u v)
    {I : Finset α} (hI_ind : G.IsIndepSet (I : Set α)) (hI_card : I.card = G.indepNum)
    (huI : u ∈ I) :
    G.dist u v + 3 ≤ 3 * (largestInducedBipartiteSubgraphSize G - G.indepNum) := by
  open scoped Classical in
  obtain ⟨p, hp⟩ := (hconn.preconnected u v).exists_walk_length_eq_dist
  have hplen : 2 ≤ p.length := by omega
  let x₁ : α := p.getVert 1
  let x₂ : α := p.getVert 2
  have h0eq : p.getVert 0 = u := p.getVert_zero
  have hadj01 : G.Adj u x₁ := by
    simpa [h0eq, x₁] using p.adj_getVert_succ (i := 0) (by omega)
  have hadj12 : G.Adj x₁ x₂ := by
    simpa [x₁, x₂] using p.adj_getVert_succ (i := 1) (by omega)
  have hdist1 : G.dist u x₁ = 1 := dist_getVert_eq_of_shortest p hp (by omega)
  have hdist2 : G.dist u x₂ = 2 := dist_getVert_eq_of_shortest p hp (by omega)
  have hx₁I : x₁ ∉ I := fun hx₁ =>
    hI_ind (Finset.mem_coe.mpr huI) (Finset.mem_coe.mpr hx₁) (G.ne_of_adj hadj01) hadj01
  have htail : ∃ S_tail : Finset ℕ,
      (∀ j ∈ S_tail, 3 ≤ j ∧ j ≤ p.length) ∧
      (∀ j ∈ S_tail, p.getVert j ∉ I) ∧
      (∀ i ∈ S_tail, ∀ j ∈ S_tail, i + 1 ≠ j) ∧
      p.length ≤ 3 * S_tail.card + 3 := by
    by_cases hd3 : 3 ≤ p.length
    · let P_tail : ℕ → Prop := fun i => i ≤ p.length - 3 ∧ p.getVert (i + 3) ∈ I
      have hno_tail : ∀ i, ¬ (P_tail i ∧ P_tail (i + 1)) := by
        intro i ⟨⟨_, hiI⟩, ⟨hi1, hi1I⟩⟩
        have hadj : G.Adj (p.getVert (i + 3)) (p.getVert (i + 4)) := by
          simpa [Nat.add_assoc] using p.adj_getVert_succ (i := i + 3) (by omega)
        exact hI_ind (Finset.mem_coe.mpr hiI) (Finset.mem_coe.mpr (by simpa [Nat.add_assoc] using hi1I))
          (G.ne_of_adj hadj) hadj
      obtain ⟨S_raw, hle_raw, havoid_raw, hnonadj_raw, hcard_raw⟩ :=
        exists_indep_avoiding_nat P_tail hno_tail (p.length - 3)
      let S_tail : Finset ℕ := S_raw.image (· + 3)
      have hcard_eq : S_tail.card = S_raw.card :=
        Finset.card_image_of_injective S_raw (fun a b hab => by omega)
      refine ⟨S_tail, ?_, ?_, ?_, ?_⟩
      · intro j hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        have := hle_raw i hi; omega
      · intro j hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        intro hmem
        exact havoid_raw i hi ⟨hle_raw i hi, hmem⟩
      · intro i hi j hj
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj
        have := hnonadj_raw a ha b hb; omega
      · rw [hcard_eq]; omega
    · exact ⟨∅, by simp, by simp, by simp, by omega⟩
  obtain ⟨S_tail, hTail_bounds, hTail_avoid, hTail_nonadj, hTail_card⟩ := htail
  have h1notTail : 1 ∉ S_tail := fun h => by have := (hTail_bounds 1 h).1; omega
  let S : Finset ℕ := insert 1 S_tail
  let J : Finset α := S.image p.getVert
  have hSle : ∀ i ∈ S, i ≤ p.length := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · omega
    · exact (hTail_bounds i hi').2
  have hinj : Set.InjOn p.getVert (S : Set ℕ) := by
    intro i hi j hj hij
    have di := dist_getVert_eq_of_shortest p hp (hSle i hi)
    have dj := dist_getVert_eq_of_shortest p hp (hSle j hj)
    rw [← di, ← dj, hij]
  have hJcard : J.card = S_tail.card + 1 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_insert_of_notMem h1notTail]
  have hdisj : Disjoint I J := by
    rw [Finset.disjoint_right]
    intro x hx
    obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hx
    rcases Finset.mem_insert.mp hiS with rfl | hi'
    · exact hx₁I
    · exact hTail_avoid i hi'
  have hJind : G.IsIndepSet (J : Set α) := by
    intro x hx y hy hxy hadj
    obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    have di := dist_getVert_eq_of_shortest p hp (hSle i hiS)
    have dj := dist_getVert_eq_of_shortest p hp (hSle j hjS)
    have h1 := dist_le_succ_of_adj (hconn.preconnected u (p.getVert i)) hadj
    have h2 := dist_le_succ_of_adj (hconn.preconnected u (p.getVert j)) hadj.symm
    rw [di, dj] at h1 h2
    have hij : i ≠ j := fun h => hxy (congrArg p.getVert h)
    rcases Finset.mem_insert.mp hiS with rfl | hi' <;>
    rcases Finset.mem_insert.mp hjS with rfl | hj'
    · exact hij rfl
    · have := (hTail_bounds j hj').1; omega
    · have := (hTail_bounds i hi').1; omega
    · have hne1 := hTail_nonadj i hi' j hj'
      have hne2 := hTail_nonadj j hj' i hi'
      omega
  have hgap : J.card + 1 ≤ largestInducedBipartiteSubgraphSize G - G.indepNum := by
    by_contra hlt
    have hsub : ∀ w ∈ (G.neighborFinset u).erase x₁, w ∈ G.neighborFinset x₁ := by
      intro w hw
      have hwx₁ : w ≠ x₁ := (Finset.mem_erase.mp hw).1
      have huw : G.Adj u w := (G.mem_neighborFinset u w).mp (Finset.mem_erase.mp hw).2
      have hw_dist : G.dist u w ≤ 1 := by
        have := G.dist_le (Walk.cons huw Walk.nil)
        simpa using this
      have hwI : w ∉ I := fun hmem =>
        hI_ind (Finset.mem_coe.mpr huI) (Finset.mem_coe.mpr hmem) (G.ne_of_adj huw) huw
      have hwJ : w ∉ J := by
        intro hmem
        obtain ⟨j, hjS, hjw⟩ := Finset.mem_image.mp hmem
        rcases Finset.mem_insert.mp hjS with rfl | hj'
        · exact hwx₁ hjw.symm
        · have dj := dist_getVert_eq_of_shortest p hp (hTail_bounds j hj').2
          have hj3 := (hTail_bounds j hj').1
          rw [hjw] at dj
          omega
      by_contra hnotadj
      have hwx₁_nadj : ¬ G.Adj x₁ w := fun h => hnotadj ((G.mem_neighborFinset x₁ w).mpr h)
      have hdisj' : Disjoint I (insert w J) := by
        rw [Finset.disjoint_insert_right]
        exact ⟨hwI, hdisj⟩
      have hind' : G.IsIndepSet ((insert w J : Finset α) : Set α) := by
        intro a ha b hb hab hadj
        have ha' := Finset.mem_insert.mp (Finset.mem_coe.mp ha)
        have hb' := Finset.mem_insert.mp (Finset.mem_coe.mp hb)
        rcases ha' with rfl | haJ <;> rcases hb' with rfl | hbJ
        · exact hab rfl
        · obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp hbJ
          rcases Finset.mem_insert.mp hjS with rfl | hj'
          · exact hwx₁_nadj hadj.symm
          · have dj := dist_getVert_eq_of_shortest p hp (hTail_bounds j hj').2
            have hstep := dist_le_succ_of_adj (hconn.preconnected u a) hadj
            have hj3 := (hTail_bounds j hj').1
            omega
        · obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp haJ
          rcases Finset.mem_insert.mp hiS with rfl | hi'
          · exact hwx₁_nadj hadj
          · have di := dist_getVert_eq_of_shortest p hp (hTail_bounds i hi').2
            have hstep := dist_le_succ_of_adj (hconn.preconnected u b) hadj.symm
            have hi3 := (hTail_bounds i hi').1
            omega
        · exact hJind (Finset.mem_coe.mpr haJ) (Finset.mem_coe.mpr hbJ) hab hadj
      have hbge := largestInducedBipartiteSubgraphSize_ge_add_indep G hdisj' hI_ind hind'
      rw [hI_card, Finset.card_insert_of_notMem hwJ] at hbge
      omega
    let A : Finset α := (G.neighborFinset u).erase x₁
    let B : Finset α := {u, x₂}
    have hAB_sub : A ∪ B ⊆ G.neighborFinset x₁ := by
      intro w hw
      rcases Finset.mem_union.mp hw with hwA | hwB
      · exact hsub w hwA
      · simp only [B, Finset.mem_insert, Finset.mem_singleton] at hwB
        rcases hwB with hw | hw
        · rw [hw]; exact (G.mem_neighborFinset x₁ u).mpr hadj01.symm
        · rw [hw]; exact (G.mem_neighborFinset x₁ x₂).mpr hadj12
    have hAB_disj : Disjoint A B := by
      rw [Finset.disjoint_right]
      intro w hwB hwA
      have huw : G.Adj u w := (G.mem_neighborFinset u w).mp (Finset.mem_erase.mp hwA).2
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hwB
      rcases hwB with hwu | hwx₂
      · subst hwu; exact G.loopless.irrefl w huw
      · rw [hwx₂] at huw
        have hle1 : G.dist u x₂ ≤ 1 := by simpa using G.dist_le (Walk.cons huw Walk.nil)
        omega
    have hux₂ : u ≠ x₂ := by
      intro h; rw [h, G.dist_self] at hdist2; omega
    have hBcard : B.card = 2 := Finset.card_pair hux₂
    have hx₁_mem : x₁ ∈ G.neighborFinset u := (G.mem_neighborFinset u x₁).mpr hadj01
    have hAcard : A.card = G.degree u - 1 := by
      rw [Finset.card_erase_of_mem hx₁_mem, G.card_neighborFinset_eq_degree]
    have hdeg_pos : 1 ≤ G.degree u := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.one_le_card.mpr ⟨x₁, hx₁_mem⟩
    have hdeg_le : A.card + B.card ≤ G.degree x₁ := by
      calc A.card + B.card = (A ∪ B).card := (Finset.card_union_of_disjoint hAB_disj).symm
        _ ≤ (G.neighborFinset x₁).card := Finset.card_le_card hAB_sub
        _ = G.degree x₁ := G.card_neighborFinset_eq_degree x₁
    have hmax := hdu x₁ hadj01
    omega
  omega

/-- **Sharp Max-Degree Distance–Gap Theorem:**
For every finite connected simple graph `G` and every pair of distinct local degree maxima
`u, v` (`G.degree u = G.maxDegree`, `G.degree v = G.maxDegree`, `u ≠ v`),
`G.dist u v + 2 ≤ 3 * (largestInducedBipartiteSubgraphSize G - G.indepNum)`. -/
theorem dist_add_two_local_peaks (G : SimpleGraph α)
    [DecidableRel G.Adj] (hconn : G.Connected) {u v : α}
    (hdu : ∀ w, G.Adj u w → G.degree w ≤ G.degree u) (hdv : ∀ w, G.Adj v w → G.degree w ≤ G.degree v) (huv : u ≠ v) :
    G.dist u v + 2 ≤ 3 * (largestInducedBipartiteSubgraphSize G - G.indepNum) := by
  open scoped Classical in
  obtain ⟨I, hI_ind, hI_card⟩ := exists_max_indepSet G
  have hd_pos : 1 ≤ G.dist u v := by
    have hne0 : G.dist u v ≠ 0 := by
      intro h0
      have := (hconn.preconnected u v).dist_eq_zero_iff.mp h0
      exact huv this
    omega
  by_cases hd1 : G.dist u v = 1
  · obtain ⟨p, hp⟩ := (hconn.preconnected u v).exists_walk_length_eq_dist
    have hplen1 : p.length = 1 := by omega
    have hadj : G.Adj u v := by
      have h0 := p.getVert_zero
      have h1 : p.getVert 1 = v := by simpa [hplen1] using p.getVert_length
      simpa [h0, h1] using p.adj_getVert_succ (i := 0) (by omega)
    have hex : ∃ w : α, w ∉ I := by
      by_cases huI : u ∈ I
      · exact ⟨v, fun hvI => hI_ind (Finset.mem_coe.mpr huI) (Finset.mem_coe.mpr hvI) huv hadj⟩
      · exact ⟨u, huI⟩
    obtain ⟨w, hwI⟩ := hex
    have hdisj : Disjoint I {w} := Finset.disjoint_singleton_right.mpr hwI
    have hind : G.IsIndepSet (({w} : Finset α) : Set α) := by
      intro a ha b hb hab
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
      exact absurd (ha.trans hb.symm) hab
    have hbge := largestInducedBipartiteSubgraphSize_ge_add_indep G hdisj hI_ind hind
    rw [hI_card, Finset.card_singleton] at hbge
    omega
  · have hd2 : 2 ≤ G.dist u v := by omega
    by_cases huI : u ∈ I
    · have := dist_add_three_of_local_peak_in_indep G hconn hdu hd2 hI_ind hI_card huI
      omega
    · by_cases hvI : v ∈ I
      · rw [G.dist_comm] at hd2 ⊢
        have := dist_add_three_of_local_peak_in_indep G hconn hdv hd2 hI_ind hI_card hvI
        omega
      · obtain ⟨p, hp⟩ := (hconn.preconnected u v).exists_walk_length_eq_dist
        let P : ℕ → Prop := fun i => i ≤ p.length ∧ p.getVert i ∈ I
        have hno : ∀ i, ¬ (P i ∧ P (i + 1)) := by
          intro i ⟨⟨_, hiI⟩, ⟨hi1, hi1I⟩⟩
          have hadj : G.Adj (p.getVert i) (p.getVert (i + 1)) :=
            p.adj_getVert_succ (by omega)
          exact hI_ind (Finset.mem_coe.mpr hiI) (Finset.mem_coe.mpr hi1I)
            (G.ne_of_adj hadj) hadj
        have hP0 : ¬ P 0 := fun ⟨_, h⟩ => huI (by simpa [p.getVert_zero] using h)
        have hPd : ¬ P p.length := fun ⟨_, h⟩ => hvI (by simpa [p.getVert_length] using h)
        obtain ⟨S, hSle, hSavoid, hSnonadj, hScard⟩ :=
          exists_indep_avoiding_endpoints_nat p.length (by omega) P hno hP0 hPd
        let J : Finset α := S.image p.getVert
        have hinj : Set.InjOn p.getVert (S : Set ℕ) := by
          intro i hi j hj hij
          have di := dist_getVert_eq_of_shortest p hp (hSle i hi)
          have dj := dist_getVert_eq_of_shortest p hp (hSle j hj)
          rw [← di, ← dj, hij]
        have hJcard : J.card = S.card := Finset.card_image_of_injOn hinj
        have hdisj : Disjoint I J := by
          rw [Finset.disjoint_right]
          intro x hx
          obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hx
          intro hiI
          exact hSavoid i hiS ⟨hSle i hiS, hiI⟩
        have hJind : G.IsIndepSet (J : Set α) := by
          intro x hx y hy hxy hadj
          obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
          obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
          have di := dist_getVert_eq_of_shortest p hp (hSle i hiS)
          have dj := dist_getVert_eq_of_shortest p hp (hSle j hjS)
          have h1 := dist_le_succ_of_adj (hconn.preconnected u (p.getVert i)) hadj
          have h2 := dist_le_succ_of_adj (hconn.preconnected u (p.getVert j)) hadj.symm
          rw [di, dj] at h1 h2
          have hij : i ≠ j := fun h => hxy (congrArg p.getVert h)
          have hne1 := hSnonadj i hiS j hjS
          have hne2 := hSnonadj j hjS i hiS
          omega
        have hbge := largestInducedBipartiteSubgraphSize_ge_add_indep G hdisj hI_ind hJind
        rw [hI_card, hJcard] at hbge
        omega

end SimpleGraph
