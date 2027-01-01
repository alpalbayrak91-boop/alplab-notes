import Centers

/-! Two vertices that can each be removed while retaining distance-three
connectivity. No finiteness of the ambient vertex type is needed. -/

namespace Centers

open SimpleGraph Finset
variable {V : Type*} {G : SimpleGraph V}

/-- Grow a proper linked subset from a fixed root. Its last added vertex
can be deleted without breaking the cut condition, and differs from the root. -/
private theorem grow_to_leaf [DecidableEq V] {J : Finset V} (L : Linked G J)
    {r : V} (A : Finset V) (sub : A ⊆ J) (root : r ∈ A)
    (link : Linked G A) (proper : A ≠ J) :
    ∃ z ∈ J, z ≠ r ∧ Linked G (J.erase z) := by
  obtain ⟨x,hx,z,hz,hnew,hd⟩ := L A sub ⟨r,root⟩ proper
  by_cases done : insert z A = J
  · refine ⟨z,hz,fun e => hnew (e.symm ▸ root),?_⟩
    rw [← done, erase_insert hnew]
    exact link
  exact grow_to_leaf L (insert z A) (insert_subset_iff.mpr ⟨hz,sub⟩)
    (mem_insert_of_mem root) (link.insert ⟨x,hx,hd⟩) done
termination_by J.card - A.card
decreasing_by
  rw [card_insert_of_notMem hnew]
  have hlt : A.card < J.card :=
    card_lt_card ⟨sub,fun h => proper (Finset.Subset.antisymm sub h)⟩
  omega

/-- Choose a removable vertex other than a prescribed root. -/
theorem leaf_away {J : Finset V} (L : Linked G J) (size : 2 ≤ J.card)
    [DecidableEq V] {r : V} (hr : r ∈ J) :
    ∃ z ∈ J, z ≠ r ∧ Linked G (J.erase z) := by
  have link : Linked G {r} :=
    (eligible_singleton (G:=G) (Set.mem_univ r)).2.2.2
  have proper : ({r} : Finset V) ≠ J := by
    intro he
    rw [← he, card_singleton] at size
    omega
  exact grow_to_leaf L {r} (singleton_subset_iff.mpr hr) (mem_singleton_self r) link proper

/-- At least two distinct centers are individually removable. -/
theorem two_leaf {J : Finset V} (L : Linked G J) (size : 2 ≤ J.card)
    [DecidableEq V] :
    ∃ a ∈ J, ∃ b ∈ J, a ≠ b ∧ Linked G (J.erase a) ∧ Linked G (J.erase b) := by
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < J.card by omega)
  obtain ⟨a,ha,_,la⟩ := leaf_away L size hr
  obtain ⟨b,hb,hne,lb⟩ := leaf_away L size ha
  exact ⟨a,ha,b,hb,hne.symm,la,lb⟩

#print axioms leaf_away
#print axioms two_leaf
end Centers
