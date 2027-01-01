import CentersAttain
import CentersPeak

/-! Terminals moved to their attachment ports in the sharp chain graph
are even global degree maxima. The resulting average attains the peak
bound for every order and parameter. -/
namespace Centers.Sharp
open SimpleGraph Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open scoped Classical
variable {X : Type}

def terminalPort (m : ℕ) (cut : X → Bool) (x : X) : Node m X :=
  .inl (side m (cut x),.inr (.inr x))

theorem terminalPort_inj (m : ℕ) (cut : X → Bool) : Function.Injective (terminalPort m cut) := by
  intro x y he
  simp [terminalPort] at he
  exact he.2

theorem port_distance (m : ℕ) (cut : X → Bool) (x y : X) (hne : x ≠ y) :
    (graph m cut).dist (terminalPort m cut x) (terminalPort m cut y) =
      1 + 3*m*(if cut x = cut y then 0 else 1) := by
  refine le_antisymm (ends m cut _ _ _ _) ?_
  let nx := terminalPort m cut x
  let ny := terminalPort m cut y
  have hx : (graph m cut).dist (leaf m x) nx = 1 := dist_eq_one_iff_adj.mpr ⟨rfl,rfl⟩
  have hy : (graph m cut).dist ny (leaf m y) = 1 := dist_eq_one_iff_adj.mpr ⟨rfl,rfl⟩
  have ht := (connected m cut).dist_triangle (u:=leaf m x) (v:=nx) (w:=ny)
  have ht' := (connected m cut).dist_triangle (u:=leaf m x) (v:=ny) (w:=leaf m y)
  have hd := distance_exact m cut x y hne
  change _ ≤ (graph m cut).dist nx ny
  omega

variable {m : ℕ} {cut : X → Bool}

/-- Each clique member has at most one exterior neighbor. -/
theorem one_outer {a : Row m × Port X} {w z : Outer m X}
    (hw : touches cut a w) (hz : touches cut a z) : w=z := by
  rcases a with ⟨i,(b|(b|x))⟩
  · rcases w with r|y <;> rcases z with t|u <;> cases b <;>
      simp only [touches] at hw hz
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · exact congrArg Sum.inl (hw.symm.trans hz)
  · rcases w with r|y <;> exact False.elim hw
  · rcases w with r|y <;> rcases z with t|u <;>
      simp only [touches] at hw hz
    exact congrArg Sum.inr (hw.1.symm.trans hz.1)

/-- For an exterior vertex and a port name, the row is unique. -/
theorem one_row {i k : Row m} {p : Port X} {w : Outer m X}
    (hi : touches cut (i,p) w) (hk : touches cut (k,p) w) : i=k := by
  rcases p with b|(b|x)
  · rcases w with r|y <;> cases b <;> simp only [touches] at hi hk
    · exact Fin.ext (hi.trans hk.symm)
    · exact hi.trans hk.symm
  · rcases w with r|y <;> exact False.elim hi
  · rcases w with r|y
    · exact False.elim hi
    · exact hi.2.trans hk.2.symm

def encodeNeighbor (u v : Node m X) : Port X :=
  match v,u with
  | .inl q,_ => q.2
  | .inr _,.inl q => q.2
  | .inr _,.inr _ => .inl false

theorem encodeNeighbor_inj {u v w : Node m X} (hv : (graph m cut).Adj u v)
    (hw : (graph m cut).Adj u w) (e : encodeNeighbor u v = encodeNeighbor u w) : v=w := by
  rcases u with ⟨i,p⟩ | a <;> rcases v with ⟨k,q⟩ | b <;> rcases w with ⟨l,r⟩ | c
  · exact congrArg Sum.inl (Prod.ext (hv.1.symm.trans hw.1) e)
  · exact False.elim (hv.2 (Prod.ext hv.1 e.symm))
  · exact False.elim (hw.2 (Prod.ext hw.1 e))
  · exact congrArg Sum.inr (one_outer hv hw)
  · change q=r at e
    subst r
    exact congrArg Sum.inl (Prod.ext (one_row hv hw) rfl)
  · exact False.elim hw
  · exact False.elim hv
  · exact False.elim hv

variable [Fintype X] (m : ℕ) (cut : X → Bool)
  [DecidableRel (graph m cut).Adj]

theorem degree_bound (u : Node m X) :
    (graph m cut).degree u ≤ Fintype.card (Port X) := by
  rw [← card_neighborSet_eq_degree]
  apply Fintype.card_le_of_injective (fun z : (graph m cut).neighborSet u => encodeNeighbor u z.val)
  intro v w e
  exact Subtype.ext (encodeNeighbor_inj (cut:=cut) (u:=u) v.property w.property e)

theorem port_degree (x : X) :
    (graph m cut).degree (terminalPort m cut x) = Fintype.card (Port X) := by
  refine le_antisymm (degree_bound m cut _) ?_
  rw [← card_neighborSet_eq_degree]
  let p : Port X := .inr (.inr x)
  let i := side m (cut x)
  let f (q : Port X) : Node m X := if q=p then leaf m x else .inl (i,q)
  have adj (q : Port X) : (graph m cut).Adj (terminalPort m cut x) (f q) := by
    by_cases h : q=p
    · rw [show f q = leaf m x by simp [f,h]]
      exact ⟨rfl,rfl⟩
    · rw [show f q = .inl (i,q) by simp [f,h]]
      exact ⟨rfl,fun e => h (congrArg Prod.snd e).symm⟩
  have left (q : Port X) : encodeNeighbor (terminalPort m cut x) (f q) = q := by
    by_cases h : q=p
    · subst q
      simp [f,encodeNeighbor,terminalPort,leaf,p]
    · simp [f,h,encodeNeighbor,terminalPort]
  apply Fintype.card_le_of_injective
    (fun q : Port X => (⟨f q,adj q⟩ : (graph m cut).neighborSet (terminalPort m cut x)))
  intro q r e
  exact (left q).symm.trans ((congrArg (encodeNeighbor (terminalPort m cut x))
    (congrArg Subtype.val e)).trans (left r))

theorem port_peak (x : X) : IsPeak (graph m cut) (terminalPort m cut x) := by
  intro y _
  rw [port_degree]
  exact degree_bound m cut y

theorem port_global (x : X) :
    (graph m cut).degree (terminalPort m cut x) = (graph m cut).maxDegree := by
  refine le_antisymm (degree_le_maxDegree _ _) ?_
  rw [port_degree]
  exact maxDegree_le_of_forall_degree_le _ _ (degree_bound m cut)

#print axioms port_distance
#print axioms port_degree
#print axioms port_peak
#print axioms port_global
end
end Centers.Sharp

namespace Terminals.STBudget
open Centers SimpleGraph TerminalLaw Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open scoped Classical
variable {X V : Type*}
theorem exact_peak_average (m : ℕ) (S : Finset X) (hsize : 2 ≤ S.card)
    (L : X → Bool) (G : SimpleGraph V) (j : X ↪ V)
    (hd : ∀ x y, x ≠ y → G.dist (j x) (j y) = 1 + 3*m*(if L x = L y then 0 else 1))
    (hcut : (∑ x ∈ S, ∑ y ∈ S, sep L x y) = 2 * ((S.card^2 / 4 : ℕ) : ℝ)) :
    terminalAverage G (S.map j) = 1 + 3*(m:ℝ) * balancedFactor S.card := by
  have hcard : (2:ℝ) ≤ S.card := by exact_mod_cast hsize
  have hpos : (0:ℝ) < (S.card:ℝ)*((S.card:ℝ)-1) :=
    mul_pos (by linarith) (by linarith)
  have hreal (x y : X) (hxy : x ≠ y) :
      (G.dist (j x) (j y) : ℝ) = 1 + 3*(m:ℝ)*sep L x y := by
    rw [hd x y hxy]
    by_cases h : L x = L y <;> simp [sep, h]
  have hsum : (∑ x ∈ S, ∑ y ∈ S, (G.dist (j x) (j y) : ℝ)) =
      1 * ((S.card:ℝ)*((S.card:ℝ)-1)) + 3*(m:ℝ) * (2 * ((S.card^2 / 4 : ℕ) : ℝ)) := by
    rw [← sum_offDiag_eq S (fun x y => (G.dist (j x) (j y) : ℝ)) (by simp)]
    calc
      _ = ∑ i ∈ S.offDiag, (1 + 3*(m:ℝ)*sep L i.1 i.2) :=
        sum_congr rfl fun i hi => hreal _ _ (mem_offDiag.mp hi).2.2
      _ = _ := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
          sum_offDiag_eq S (sep L) (by intro x; simp [sep]), hcut, card_offDiag_real]
        ring
  unfold terminalAverage balancedFactor
  simp only [sum_map, card_map]
  rw [hsum, add_div, mul_div_cancel_right₀ _ hpos.ne', mul_div_assoc]

theorem sharp_peak_average (m k : ℕ) (hk : 2 ≤ k) :
    ∃ V : Type, ∃ G : SimpleGraph V, ∃ (_ : Fintype V) (_ : DecidableRel G.Adj),
    Nontrivial V ∧ G.Connected ∧
    coverMin G = m+1 ∧ bipartiteOrder G - G.indepNum = m+1 ∧
    ∃ S : Finset V, S.card = k ∧
      (∀ x ∈ S, IsPeak G x ∧ G.degree x = G.maxDegree) ∧
      terminalAverage G S = 1 + 3*(m:ℝ)*balancedFactor k := by
  let T := (univ : Finset (Fin k))
  have ht : T.card = k := by simp [T]
  obtain ⟨L,hcut⟩ := balanced_cut T
  let e : Fin k ↪ Sharp.Node m (Fin k) := ⟨Sharp.terminalPort m L, Sharp.terminalPort_inj m L⟩
  have P := Sharp.parameters m L
  refine ⟨Sharp.Node m (Fin k), Sharp.graph m L, inferInstance,inferInstance,
    Sharp.node_nontrivial m (Fin k),Sharp.connected m L,P.1,P.2,
    T.map e,(card_map e).trans ht,?_,?_⟩
  · intro x hx
    obtain ⟨a,_,rfl⟩ := mem_map.mp hx
    exact ⟨Sharp.port_peak m L a,Sharp.port_global m L a⟩
  have h := exact_peak_average m T (by omega) L (Sharp.graph m L) e
    (Sharp.port_distance m L) hcut
  rwa [ht] at h

#print axioms exact_peak_average
#print axioms sharp_peak_average
end
end Terminals.STBudget
