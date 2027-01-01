import EqMain
import BudgetRealize
import Optimal
import BudgetExact

/-! Classification of prescribed extremal terminal profiles, independent
of the ambient vertex set. The positive support is specified. Zero-weight
pairs impose no metric constraint. The same classification applies for
each of the two parameter bounds and for both exact values together. -/
namespace Terminals.STBudget
open Centers SimpleGraph TerminalLaw Finset Stability Tight
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
universe v
variable {X V : Type} {I : Type v}

def restrictCuts (j : X → V) (L : List (V → Bool)) := L.map (fun f => f ∘ j)

theorem restrict_steps (j : X → V) (L : List (V → Bool)) (x y : X) :
    steps (restrictCuts j L) x y = steps L (j x) (j y) := by
  simp [restrictCuts, steps, sep, Function.comp_def]

theorem restrict_laminar [Fintype X] [Fintype V] (j : X → V) (L : List (V → Bool))
    (hl : laminar univ L) : laminar univ (restrictCuts j L) := by
  intro f hf g hg
  obtain ⟨f,hf0,rfl⟩ := List.mem_map.mp hf
  obtain ⟨g,hg0,rfl⟩ := List.mem_map.mp hg
  obtain ⟨a,b,t⟩ := hl f hf0 g hg0
  exact ⟨a,b,fun x _ => t (j x) (mem_univ _)⟩

/-- A graph attaining the optimum and prescribing every positive-demand distance. -/
def Profile (P : ℕ → ℕ → Prop) (m : ℕ) (pairs : Finset I) (x y : I → X) (w : I → ℝ)
    (f : X → Bool) (D : I → ℝ) :=
  ∃ V : Type, ∃ G : SimpleGraph V, Nontrivial V ∧ Finite V ∧ G.Connected ∧
    P (coverMin G) (bipartiteOrder G - G.indepNum) ∧
    ∃ j : X → V, Function.Injective j ∧ cost G j pairs x y w = optimum m pairs x y w f ∧
    ∀ i ∈ pairs, 0 < w i → (G.dist (j (x i)) (j (y i)):ℝ) = D i

/-- A certificate stated purely on the label set, with no reference to a graph. -/
def Pattern [Fintype X] (m : ℕ) (pairs : Finset I) (x y : I → X) (w : I → ℝ) (D : I → ℝ) :=
  ∃ L : List (X → Bool), L.length = m ∧ laminar univ L ∧
    (∀ c ∈ L, Best pairs x y w c) ∧
    ∀ i ∈ pairs, 0 < w i → D i = 3 + 3*steps L (x i) (y i)

variable [Fintype X] (m : ℕ) (pairs : Finset I) (x y : I → X) (w : I → ℝ)
  {f : X → Bool} (D : I → ℝ)
  (hw : ∀ i ∈ pairs, 0 ≤ w i) (hne : ∀ i ∈ pairs, x i ≠ y i)
  (pos : 0 < ∑ i ∈ pairs, w i) (best : Best pairs x y w f)

include hw hne pos best in
/-- The parameter predicate may be any class containing the common
exact value and entailing the cover bound on all admissible graphs. -/
theorem profile_iff (P : ℕ → ℕ → Prop) (admitExact : P (m+1) (m+1))
    (cap : ∀ a g, a ≤ g → P a g → a ≤ m+1) :
    Profile P m pairs x y w f D ↔ Pattern m pairs x y w D := by
  constructor
  · rintro ⟨V,G,nt,fin,conn,pm,j,inj,eq,hd⟩
    let : Fintype V := Fintype.ofFinite V
    have hc := cap _ _ (coverMin_le_gap G) pm
    have hb : ∀ c : V → Bool, ∑ i ∈ pairs, w i * sep c ((j ∘ x) i) ((j ∘ y) i) ≤
        valCut pairs x y w f := fun c => best (c ∘ j)
    obtain ⟨L,hl,lam,tight,optimal⟩ :=
      (equality_iff conn hc pairs (j ∘ x) (j ∘ y) w (valCut pairs x y w f) hw
        (fun i hi => fun h => hne i hi (inj h)) pos hb).mp eq
    refine ⟨restrictCuts j L,by simpa [restrictCuts] using hl,restrict_laminar j L lam,?_,?_⟩
    · intro c hm
      obtain ⟨c,hm0,rfl⟩ := List.mem_map.mp hm
      intro g
      exact (best g).trans (optimal c hm0).symm.le
    · intro i hi hp
      rw [restrict_steps,← hd i hi hp]
      exact tight i hi hp
  · rintro ⟨L,hl,lam,optimal,hd⟩
    obtain ⟨V,G,nt,fin,conn,j,inj,hc,hg,dist⟩ := univ_realise L lam
    refine ⟨V,G,nt,fin,conn,by rwa [hc,hg,hl],j,inj,?_,?_⟩
    · have hval : (∑ i ∈ pairs, w i * steps L (x i) (y i)) =
          L.length * valCut pairs x y w f :=
        (cost_iff pairs x y w _ hw best L).2.mpr fun c hm =>
          le_antisymm (best c) (optimal c hm f)
      unfold cost optimum
      calc
        _ = ∑ i ∈ pairs, w i * (3+3*steps L (x i) (y i)) := by
          exact sum_congr rfl fun i hi => by rw [dist _ _ (hne i hi)]
        _ = _ := by
          simp only [mul_add,mul_assoc,Finset.sum_add_distrib]
          rw [show (∑ i ∈ pairs, w i * 3) = 3*(∑ i ∈ pairs, w i) by rw [← sum_mul,mul_comm]]
          have e : (∑ i ∈ pairs, w i * (3 * steps L (x i) (y i))) =
              3 * (∑ i ∈ pairs, w i * steps L (x i) (y i)) := by
            rw [mul_sum]
            exact sum_congr rfl fun i _ => by ring
          rw [e,hval,hl]
    · intro i hi hp
      rw [dist _ _ (hne i hi),hd i hi hp]

include hw hne pos best in
/-- The support-distance profiles are identical for the cover bound,
the gap bound, and simultaneous exact values of both parameters. -/
theorem profiles :
    (Profile (fun a _ => a ≤ m+1) m pairs x y w f D ↔ Pattern m pairs x y w D) ∧
    (Profile (fun _ g => g ≤ m+1) m pairs x y w f D ↔ Pattern m pairs x y w D) ∧
    (Profile (fun a g => a = m+1 ∧ g = m+1) m pairs x y w f D ↔ Pattern m pairs x y w D) := by
  refine ⟨?_,?_,?_⟩
  · exact profile_iff m pairs x y w D hw hne pos best (fun a _ => a ≤ m+1)
      le_rfl (fun _ _ _ a => a)
  · exact profile_iff m pairs x y w D hw hne pos best (fun _ g => g ≤ m+1)
      le_rfl (fun _ _ e a => e.trans a)
  · exact profile_iff m pairs x y w D hw hne pos best (fun a g => a = m+1 ∧ g = m+1)
      ⟨rfl,rfl⟩ (fun _ _ _ a => a.1.le)

include hw hne pos best in
/-- Under the gap constraint every optimizer saturates both parameters.
Injectivity of the placement is unnecessary for this implication. -/
theorem saturated [Nontrivial V] [Finite V] {G : SimpleGraph V} (conn : G.Connected)
    (j : X → V) (cap : bipartiteOrder G - G.indepNum ≤ m+1)
    (eq : cost G j pairs x y w = optimum m pairs x y w f) :
    coverMin G = m+1 ∧ bipartiteOrder G - G.indepNum = m+1 := by
  have lower := coverMin_pos conn
  have upperGap := coverMin_le_gap G
  have mx : 0 < valCut pairs x y w f := by
    have := Tree.strict_half pairs x y w (valCut pairs x y w f) hne pos best
    linarith
  by_cases lt : coverMin G < m+1
  · have le := Terminals.upper conn j pairs x y w hw best (m:=coverMin G-1) (by omega)
    rw [eq] at le
    have ht : ((coverMin G-1:ℕ):ℝ) < (m:ℝ) := by
      exact_mod_cast (show coverMin G-1 < m by omega)
    unfold optimum at le
    linarith [mul_lt_mul_of_pos_right ht mx]
  · omega

#print axioms profile_iff
#print axioms profiles
#print axioms saturated
end
end Terminals.STBudget
