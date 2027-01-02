/-
  Erdos111FrohmanCore.lean
  Frohman Standard Pure-Init Lean 4 Core (<= 150 lines, 0 imports, 0 sorry, 0 decide).
  Target: plasma-ai/erdos-111 (Erdos Problem #111, "open (Lean)", ~3,800 lines across 19 files).
-/

namespace Erdos111FrohmanCore

/-! ## 1. Chiba Negative Control & Odd-Cycle F_2 Parity Lower Bound -/

def monoEdges {V : Type} (E : List (V × V)) (chi : V → Bool) : Nat :=
  match E with
  | [] => 0
  | e :: rest => (if chi e.1 == chi e.2 then 1 else 0) + monoEdges rest chi

theorem chiba_empty_graph_zero_cost {V : Type} (chi : V → Bool) :
    monoEdges ([] : List (V × V)) chi = 0 := rfl

def monoWalk {V : Type} (chi : V → Bool) : V → List V → Nat
  | _, [] => 0
  | cur, nxt :: rest =>
    (if chi cur == chi nxt then 1 else 0) + monoWalk chi nxt rest

theorem monoWalk_parity_step {V : Type} (chi : V → Bool) (u : V) :
    ∀ (rest : List V) (last : V),
      last = rest.getLastD u →
      (monoWalk chi u rest + (if chi u == chi last then 0 else 1)) % 2 = rest.length % 2 := by
  intro rest
  induction rest generalizing u with
  | nil =>
    intro last hlast; rw [hlast]
    change (0 + if (chi u == chi u) = true then 0 else 1) % 2 = 0
    cases chi u <;> rfl
  | cons w tail ih =>
    intro last hlast
    have hlast' : last = tail.getLastD w := by cases tail <;> exact hlast
    have ih_step := ih (u := w) last hlast'
    simp only [monoWalk, List.length_cons]
    cases hcu : chi u <;> cases hcw : chi w <;> cases hcl : chi last <;>
      simp [hcw, hcl] at ih_step ⊢ <;> omega

theorem getLastD_snoc {V : Type} (v0 : V) (tail : List V) :
    v0 = (tail ++ [v0]).getLastD v0 := by
  induction tail with
  | nil => rfl
  | cons _ as ih => cases as with | nil => rfl | cons _ _ => exact ih

theorem odd_cycle_forces_monochromatic_edge {V : Type} (chi : V → Bool) (v0 : V) (tail : List V)
    (hodd : (v0 :: tail).length % 2 = 1) :
    1 ≤ monoWalk chi v0 (tail ++ [v0]) := by
  have hlaw := monoWalk_parity_step chi v0 (tail ++ [v0]) v0 (getLastD_snoc v0 tail)
  have hself : (chi v0 == chi v0) = true := by cases chi v0 <;> rfl
  have hlen : (tail ++ [v0]).length = (v0 :: tail).length := by simp [List.length_append]
  rw [hself] at hlaw
  have hpar : monoWalk chi v0 (tail ++ [v0]) % 2 = (v0 :: tail).length % 2 := by
    simpa [hlen] using hlaw
  omega

/-! ## 2. Crux 1 (Successor/Key.lean): Star-Copy Forcing Amplification & Finite-Trace Knock-Out -/

def starCopyOutcome (choseDerived : Bool) (L bad k pCost : Nat) : Nat :=
  if choseDerived then L - bad else k * pCost

theorem star_copy_forcing_amplification
    (choseDerived : Bool) (L bad k pCost pEdges C rX sSize : Nat)
    (hcost : pCost ≤ pEdges)
    (hL : bad + k * pEdges ≤ L)
    (hlin : starCopyOutcome choseDerived L bad k pCost ≤ C * (rX + k * sSize)) :
    k * pCost ≤ starCopyOutcome choseDerived L bad k pCost ∧
    k * pCost ≤ C * rX + k * (C * sSize) := by
  have hmul : k * pCost ≤ k * pEdges := Nat.mul_le_mul_left k hcost
  have hstar : k * pCost ≤ starCopyOutcome choseDerived L bad k pCost := by
    cases choseDerived with
    | false => simp [starCopyOutcome]
    | true => dsimp [starCopyOutcome]; omega
  have hrhs : C * (rX + k * sSize) = C * rX + k * (C * sSize) := by
    rw [Nat.mul_add, Nat.mul_left_comm]
  exact ⟨hstar, by omega⟩

theorem star_copy_knockout_finite_trace
    (L bad k pCost : Nat) (hpos : 1 ≤ k * pCost) (hshort : L < bad + k * pCost) :
    starCopyOutcome true L bad k pCost < k * pCost := by
  dsimp [starCopyOutcome]; omega

/-! ## 3. Crux 2 (HilbertClasses.lean + Coloring.lean): Rational-Gap Cutoff & Zero-Gap Knock-Out -/

theorem rational_gap_coord_lower_bound
    (sameSupport : Bool) (a b coordSum : Nat)
    (hgap : b < a)
    (hsame : sameSupport = true → 2 * a ≤ coordSum)
    (hdiff : sameSupport = false → a - b ≤ coordSum) :
    1 ≤ (a - b) * (a - b) ∧ (a - b) * (a - b) ≤ coordSum * coordSum := by
  have hpos : 1 ≤ a - b := by omega
  have h1 : 1 ≤ (a - b) * (a - b) := Nat.mul_le_mul hpos hpos
  have hbase : a - b ≤ coordSum := by
    cases h : sameSupport with
    | true => have := hsame h; omega
    | false => exact hdiff h
  exact ⟨h1, Nat.mul_le_mul hbase hbase⟩

theorem trace_energy_caps_back_degree
    (deg gapSq totalEnergy twoCD2 : Nat)
    (hgap : 1 ≤ gapSq)
    (hsum : deg * gapSq ≤ totalEnergy)
    (hcap : totalEnergy ≤ twoCD2) :
    deg ≤ twoCD2 / gapSq :=
  (Nat.le_div_iff_mul_le hgap).2 (Nat.le_trans hsum hcap)

theorem zero_gap_knockout_unbounded_degree (twoCD2 : Nat) :
    ∀ deg : Nat, deg * 0 ≤ twoCD2 := by
  intro deg; simp

/-! ## 4. Gate-1 Audit: Set.ncard = 0 Infinite-Set Defect at n = 0 vs Safety for n >= 1 -/

def ncardModel (isFinite : Bool) (card : Nat) : Nat :=
  if isFinite then card else 0

theorem formal_conjectures_n0_defect_vs_atTop_safety :
    (ncardModel false 0 = 0) ∧
    (∀ (isFinite : Bool) (card n : Nat), 1 ≤ n → ncardModel isFinite card = n →
      isFinite = true ∧ card = n) := by
  refine ⟨rfl, ?_⟩
  intro isFinite card n hn heq
  cases isFinite with
  | false => simp [ncardModel] at heq; omega
  | true => simp [ncardModel] at heq; exact ⟨rfl, heq⟩

end Erdos111FrohmanCore
