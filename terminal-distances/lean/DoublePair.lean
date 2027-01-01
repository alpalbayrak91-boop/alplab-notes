import LeafPair
import LeafCost

/-! Isolate two center fibers by cuts of mass three. First choose a
removable center a and a surviving neighbor z. In the remaining set,
choose b away from z so that retracting a to z leaves the b fiber fixed. -/
namespace Centers
open SimpleGraph TerminalLaw Terminals Finset

variable {V : Type*} {G : SimpleGraph V}

theorem double_pair [DecidableEq V] {J : Finset V} {m : ℕ}
    (conn : G.Connected) (L : Linked G J) (size : J.card = m+1) (hm : 2 ≤ m) :
    ∃ a ∈ J, ∃ b ∈ J, a ≠ b ∧
      ∀ p : V → V, (∀ x, p x ∈ J) → ∃ P : Terminals.Mix V,
        P.mass = 3*((m-2:ℕ):ℝ) ∧
        ∀ x y, (G.dist (p x) (p y):ℝ) ≤ P.val x y +
          3*TerminalLaw.sep (fun t => decide (p t=a)) x y +
          3*TerminalLaw.sep (fun t => decide (p t=b)) x y := by
  obtain ⟨r, hr⟩ := card_pos.mp (show 0 < J.card by omega)
  obtain ⟨a, ha, _, la⟩ := leaf_away L (by omega) hr
  have n : (J.erase a).card = m := by rw [card_erase_of_mem ha, size]; omega
  have nonempty : (J.erase a).Nonempty := card_pos.mp (by omega)
  obtain ⟨z, hz, w, hw, hw', hd⟩ := L (J.erase a) (erase_subset _ _) nonempty
    (by intro e; rw [e] at n; omega)
  have he : w = a := Classical.byContradiction fun h => hw' (mem_erase.mpr ⟨h,hw⟩)
  subst w
  obtain ⟨b, hb, hbz, lb⟩ := leaf_away la (by omega) hz
  obtain ⟨hba, hbJ⟩ := mem_erase.mp hb
  refine ⟨a,ha,b,hbJ,hba.symm,?_⟩
  intro p hp
  let f (t : V) := if p t = a then z else p t
  have hf (t : V) : f t ∈ J.erase a := by
    unfold f
    split
    · exact hz
    · exact mem_erase.mpr ⟨by assumption, hp t⟩
  have cut : (fun t => decide (f t = b)) = (fun t => decide (p t = b)) := by
    funext t
    by_cases h : p t = a
    · simp [f,h,hba.symm,hbz.symm]
    · simp [f,h]
  obtain ⟨P,mass,cost⟩ := Centers.last conn la hb lb (m:=m-1)
    (by omega) (by omega) f hf
  refine ⟨P,?_,?_⟩
  · rw [show m - 1 - 1 = m - 2 by omega] at mass
    exact mass
  intro x y
  have lift : (G.dist (p x) (p y) : ℝ) ≤ (G.dist (f x) (f y) : ℝ) +
      3 * sep (fun t => decide (p t = a)) x y := by
    by_cases hx : p x = a <;> by_cases hy : p y = a <;> simp [hx,hy,sep,f]
    · have h := conn.dist_triangle (u:=p y) (v:=z) (w:=a)
      rw [G.dist_comm (u:=a), G.dist_comm (u:=z)]
      exact_mod_cast (show G.dist (p y) a ≤ G.dist (p y) z + 3 by omega)
    · have h := conn.dist_triangle (u:=p x) (v:=z) (w:=a)
      exact_mod_cast (show G.dist (p x) a ≤ G.dist (p x) z + 3 by omega)
  have h := cost x y
  rw [cut] at h
  linarith only [lift,h]

#print axioms double_pair
end Centers
