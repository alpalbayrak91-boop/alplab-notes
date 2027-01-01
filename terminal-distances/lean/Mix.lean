import CutLaw
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! A finite nonnegative combination of cuts, specified by its outcomes.
    No quotient objects or rational approximation are needed. -/
open TerminalLaw
open SimpleGraph
namespace Terminals
noncomputable section
set_option autoImplicit false
universe u
variable {V : Type u}

structure Mix (V : Type u) where
  Ω : Type u
  fintype : Fintype Ω
  w : Ω → ℝ
  pos : ∀ i, 0 ≤ w i
  bit : Ω → V → Bool
attribute [instance] Mix.fintype

namespace Mix
def mass (P : Mix V) := ∑ i, P.w i
def val (P : Mix V) (x y : V) := ∑ i, P.w i * sep (P.bit i) x y
lemma nonneg (P : Mix V) (x y : V) : 0 ≤ P.val x y := by
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (P.pos i) (by unfold sep; split <;> norm_num)

lemma symm (P : Mix V) (x y : V) : P.val x y = P.val y x := by
  simp only [val, sep, eq_comm]

def pull (P : Mix V) (f : V → V) : Mix V :=
  ⟨P.Ω, P.fintype, P.w, P.pos, fun i v => P.bit i (f v)⟩
@[simp] lemma pull_mass (P : Mix V) (f : V → V) : (P.pull f).mass = P.mass := rfl
@[simp] lemma pull_val (P : Mix V) (f : V → V) (x y : V) :
    (P.pull f).val x y = P.val (f x) (f y) := rfl

def add (P Q : Mix V) : Mix V :=
  ⟨P.Ω ⊕ Q.Ω, inferInstance, Sum.elim P.w Q.w, by
    rintro (i|i)
    · exact P.pos i
    · exact Q.pos i, Sum.elim P.bit Q.bit⟩

@[simp] lemma add_mass (P Q : Mix V) : (P.add Q).mass = P.mass + Q.mass := by
  unfold mass
  exact Fintype.sum_sum_type (Sum.elim P.w Q.w)
@[simp] lemma add_val (P Q : Mix V) (x y : V) :
    (P.add Q).val x y = P.val x y + Q.val x y := by
  unfold val
  exact Fintype.sum_sum_type
    (fun i : P.Ω ⊕ Q.Ω => Sum.elim P.w Q.w i * sep (Sum.elim P.bit Q.bit i) x y)

def atom (k : ℕ) (f : V → Bool) : Mix V :=
  ⟨PUnit.{u+1}, inferInstance, fun _ => k, fun _ => Nat.cast_nonneg _, fun _ => f⟩
@[simp] lemma atom_mass (k : ℕ) (f : V → Bool) : (atom k f).mass = k := by
  change (∑ _ : PUnit.{u+1}, (k : ℝ)) = k
  exact Fintype.sum_unique _
@[simp] lemma atom_val (k : ℕ) (f : V → Bool) (x y : V) :
    (atom k f).val x y = k * sep f x y := by
  change (∑ _ : PUnit.{u+1}, (k : ℝ) * sep f x y) = _
  exact Fintype.sum_unique _
end Mix

def Dom (G : SimpleGraph V) (S : Set V) (offset budget : ℕ) : Prop :=
  ∃ P : Mix V, P.mass = budget ∧
    ∀ x ∈ S, ∀ y ∈ S, (G.dist x y : ℝ) ≤ offset + P.val x y

variable {G : SimpleGraph V} {A S : Set V} {a b k : ℕ}

theorem Dom.pad (h : Dom G S a b) (le : b ≤ k) : Dom G S a k := by
  obtain ⟨P,e,t⟩ := h
  refine ⟨P.add (.atom (k-b) (fun _ => false)), ?_, ?_⟩
  · rw [Mix.add_mass, Mix.atom_mass, e, Nat.cast_sub le]; ring
  intro x hx y hy
  simpa [sep] using t x hx y hy

theorem Dom.clique (H : ∀ x ∈ S, ∀ y ∈ S, G.dist x y ≤ a) : Dom G S a 0 := by
  refine ⟨.atom 0 (fun _ => false), by simp, ?_⟩
  intro x hx y hy
  simpa using (Nat.cast_le (α:=ℝ)).mpr (H x hx y hy)

theorem Dom.extend (conn : G.Connected) (h : Dom G S a b)
    (small : ∀ x ∈ A, ∀ y ∈ A, G.dist x y ≤ a)
    {z : V} (hz : z ∈ S) (near : ∀ x ∈ A, G.dist x z ≤ k) :
    Dom G (S ∪ A) a (b+k) := by
  classical
  obtain ⟨P,hP,hval⟩ := h
  let f (x : V) := if x ∈ S then x else z
  let cut (x : V) := decide (x ∈ S)
  let Q := (P.pull f).add (.atom k cut)
  have old_new (x y : V) (hx : x ∈ S) (hy : y ∈ A) (ny : y ∉ S) :
      (G.dist x y : ℝ) ≤ a + Q.val x y := by
    have hu : (G.dist x y : ℝ) ≤ (G.dist x z : ℝ) + k := by
      exact_mod_cast (conn.dist_triangle (v:=z) (u:=x) (w:=y)).trans
        (Nat.add_le_add_left (by rw [SimpleGraph.dist_comm]; exact near y hy) _)
    have hv := hval x hx z hz
    simp [Q, f, cut, sep, hx,ny]
    linarith
  refine ⟨Q, by simp [Q,hP], ?_⟩
  intro x hx y hy
  by_cases h : x ∈ S
  · by_cases j : y ∈ S
    · simpa [Q,f,cut,sep,h,j] using hval x h y j
    · exact old_new x y h (hy.resolve_left j) j
  · by_cases j : y ∈ S
    · rw [SimpleGraph.dist_comm, Q.symm]
      exact old_new y x j (hx.resolve_left h) h
    · apply le_trans _ (le_add_of_nonneg_right (Q.nonneg x y))
      exact_mod_cast small x (hx.resolve_left h) y (hy.resolve_left j)
end
end Terminals
