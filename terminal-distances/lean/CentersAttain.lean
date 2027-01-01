import CentersExact
import CentersTransfer

/-! Sharp terminal averages at every admissible order and parameter.
The equality witness is obtained independently of the upper bound. -/

namespace TerminalLaw

open Finset

theorem balanced_product (k : ℕ) : (k/2)*(k-k/2) = k^2 / 4 := by
  obtain ⟨n, he | ho⟩ : ∃ n : ℕ, k = 2*n ∨ k = 2*n+1 := ⟨k/2, by omega⟩
  · subst k
    rw [show 2*n/2 = n by omega, show 2*n-n = n by omega,
      show (2*n)^2 = 4*(n*n) by ring]
    omega
  · subst k
    rw [show (2*n+1)/2 = n by omega, show 2*n+1-n = n+1 by omega,
      show (2*n+1)^2 = 4*(n*(n+1))+1 by ring]
    omega

/-- A balanced cut attains the upper bound on the number of ordered crossing pairs. -/
theorem balanced_cut {X : Type*} (S : Finset X) :
    ∃ L : X → Bool, (∑ x ∈ S, ∑ y ∈ S, sep L x y) = 2 * ((S.card^2 / 4 : ℕ) : ℝ) := by
  classical
  obtain ⟨A, hsub, hsize⟩ :=
    exists_subset_card_eq (show S.card/2 ≤ S.card by omega)
  let L (x : X) := decide (x ∈ A)
  have he : S.filter (fun x => L x = true) = A := by
    ext x
    simp only [mem_filter, L, decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨hsub h, h⟩⟩
  have hh : (S.filter (fun x => ¬L x = true)).card = S.card - S.card/2 := by
    have hc := card_filter_add_card_filter_not (s:=S) (fun x => L x = true)
    rw [he, hsize] at hc
    omega
  refine ⟨L, ?_⟩
  rw [sep_sum_eq, he, hsize, hh, mul_assoc, ← Nat.cast_mul, balanced_product]

end TerminalLaw

namespace Terminals
open Centers SimpleGraph TerminalLaw Finset
variable {X V : Type*}

/-- Sum the prescribed leaf distances over the embedded terminal set. -/
theorem exact_average (m : ℕ) (S : Finset X) (hsize : 2 ≤ S.card)
    (L : X → Bool) (G : SimpleGraph V) (j : X ↪ V)
    (hd : ∀ x y, x ≠ y → G.dist (j x) (j y) = 3 + 3*m*(if L x = L y then 0 else 1))
    (hcut : (∑ x ∈ S, ∑ y ∈ S, sep L x y) = 2 * ((S.card^2 / 4 : ℕ) : ℝ)) :
    terminalAverage G (S.map j) = 3 + 3*(m:ℝ) * balancedFactor S.card := by
  have hcard : (2:ℝ) ≤ S.card := by exact_mod_cast hsize
  have hpos : (0:ℝ) < (S.card:ℝ)*((S.card:ℝ)-1) :=
    mul_pos (by linarith) (by linarith)
  have hreal (x y : X) (hxy : x ≠ y) :
      (G.dist (j x) (j y) : ℝ) = 3 + 3*(m:ℝ)*sep L x y := by
    rw [hd x y hxy]
    by_cases h : L x = L y <;> simp [sep, h]
  have hsum : (∑ x ∈ S, ∑ y ∈ S, (G.dist (j x) (j y) : ℝ)) =
      3 * ((S.card:ℝ)*((S.card:ℝ)-1)) + 3*(m:ℝ) * (2 * ((S.card^2 / 4 : ℕ) : ℝ)) := by
    rw [← sum_offDiag_eq S (fun x y => (G.dist (j x) (j y) : ℝ)) (by simp)]
    calc
      _ = ∑ i ∈ S.offDiag, (3 + 3*(m:ℝ)*sep L i.1 i.2) :=
        sum_congr rfl fun i hi => hreal _ _ (mem_offDiag.mp hi).2.2
      _ = _ := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
          sum_offDiag_eq S (sep L) (by intro x; simp [sep]), hcut, card_offDiag_real]
        ring
  unfold terminalAverage balancedFactor
  simp only [sum_map, card_map]
  rw [hsum, add_div, mul_div_cancel_right₀ _ hpos.ne', mul_div_assoc]

/-- Every k ≥ 2 and m ≥ 0 is attained in a finite connected graph with
both cover minimum and bipartite gap equal to m+1. -/
theorem sharp_average (m k : ℕ) (hk : 2 ≤ k) :
    ∃ V : Type, ∃ G : SimpleGraph V, Nontrivial V ∧ Finite V ∧ G.Connected ∧
      coverMin G = m+1 ∧ bipartiteOrder G - G.indepNum = m+1 ∧
      ∃ S : Finset V, S.card = k ∧
        terminalAverage G S = 3 + 3*(m:ℝ)*balancedFactor k := by
  let T := (univ : Finset (Fin k))
  have ht : T.card = k := by simp [T]
  obtain ⟨L,hcut⟩ := balanced_cut T
  obtain ⟨V,G,hnt,hfin,hconn,j,hinj,hm,hg,hd⟩ := sharp_graph_exact m L
  let e : Fin k ↪ V := ⟨j,hinj⟩
  refine ⟨V,G,hnt,hfin,hconn,hm,hg,T.map e,(card_map e).trans ht,?_⟩
  have h := exact_average m T (by omega) L G e hd hcut
  rwa [ht] at h

#print axioms TerminalLaw.balanced_cut
#print axioms sharp_average
end Terminals
