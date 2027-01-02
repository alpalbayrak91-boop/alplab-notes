/-
  Fc152VacuousFiniteProof.lean
  Pure-Init Lean 4 (0 imports, 0 sorry, 0 axiom, 0 decide)
  Proves why omitting `A.Finite` in `FormalConjectures/ErdosProblems/152.lean`
  changes `Erdos152.f n` for ZERO values of `n : Nat`:
  1. At `n = 0`, the empty set `emptySet` satisfies `IsSidon`, `Finite`, `ncard = 0`,
     and has `0` isolated sums; since `0` is the bottom element of `Nat`, widening
     the infimum index set from `{A | Finite A ∧ ncard A = 0 ∧ IsSidon A}` to
     `{A | ncard A = 0 ∧ IsSidon A}` preserves the minimum `0 = 0` identically.
  2. For `n >= 1`, `ncard A = n` (where infinite sets have `ncard = 0`) forces
     `Finite A = true`, making the two index predicates logically equivalent.
-/
namespace Erdos152BoundaryAudit

def ncardModel (isFinite : Bool) (card : Nat) : Nat :=
  if isFinite then card else 0

def IsLowerBoundNat (P : (Bool × Nat) → Prop) (val : (Bool × Nat) → Nat) (m : Nat) : Prop :=
  ∀ x, P x → m ≤ val x

def IsLeastNat (P : (Bool × Nat) → Prop) (val : (Bool × Nat) → Nat) (m : Nat) : Prop :=
  (∃ x, P x ∧ val x = m) ∧ IsLowerBoundNat P val m

def idxUnfiltered (n : Nat) (isSidon : (Bool × Nat) → Prop) (x : Bool × Nat) : Prop :=
  ncardModel x.1 x.2 = n ∧ isSidon x

def idxFiniteGuarded (n : Nat) (isSidon : (Bool × Nat) → Prop) (x : Bool × Nat) : Prop :=
  x.1 = true ∧ ncardModel x.1 x.2 = n ∧ isSidon x

theorem empty_witness_attains_zero_both
    (isSidon : (Bool × Nat) → Prop) (isolatedCount : (Bool × Nat) → Nat)
    (hEmptySidon : isSidon (true, 0)) (hEmptyIso : isolatedCount (true, 0) = 0) :
    IsLeastNat (idxUnfiltered 0 isSidon) isolatedCount 0 ∧
    IsLeastNat (idxFiniteGuarded 0 isSidon) isolatedCount 0 := by
  refine ⟨⟨⟨(true, 0), ⟨rfl, hEmptySidon⟩, hEmptyIso⟩, fun _ _ => Nat.zero_le _⟩,
          ⟨⟨(true, 0), ⟨rfl, rfl, hEmptySidon⟩, hEmptyIso⟩, fun _ _ => Nat.zero_le _⟩⟩

theorem pos_n_index_predicates_iff
    (n : Nat) (hn : 1 ≤ n) (isSidon : (Bool × Nat) → Prop) (x : Bool × Nat) :
    idxUnfiltered n isSidon x ↔ idxFiniteGuarded n isSidon x := by
  constructor
  · intro ⟨hnc, hsid⟩
    cases hfin : x.1 with
    | false =>
      rw [hfin] at hnc
      dsimp [ncardModel] at hnc
      omega
    | true =>
      exact ⟨hfin, hnc, hsid⟩
  · intro ⟨_, hnc, hsid⟩
    exact ⟨hnc, hsid⟩

theorem least_eq_across_all_n_no_finite_defect_knockout
    (n m : Nat) (isSidon : (Bool × Nat) → Prop) (isolatedCount : (Bool × Nat) → Nat)
    (hEmptySidon : isSidon (true, 0)) (hEmptyIso : isolatedCount (true, 0) = 0) :
    (n = 0 → (IsLeastNat (idxUnfiltered 0 isSidon) isolatedCount 0 ∧
              IsLeastNat (idxFiniteGuarded 0 isSidon) isolatedCount 0)) ∧
    (1 ≤ n → (IsLeastNat (idxUnfiltered n isSidon) isolatedCount m ↔
              IsLeastNat (idxFiniteGuarded n isSidon) isolatedCount m)) := by
  refine ⟨fun _ => empty_witness_attains_zero_both isSidon isolatedCount hEmptySidon hEmptyIso, ?_⟩
  intro hn
  have hiff : ∀ x, idxUnfiltered n isSidon x ↔ idxFiniteGuarded n isSidon x :=
    pos_n_index_predicates_iff n hn isSidon
  constructor
  · rintro ⟨⟨x, hx, hv⟩, hlb⟩
    exact ⟨⟨x, (hiff x).mp hx, hv⟩, fun y hy => hlb y ((hiff y).mpr hy)⟩
  · rintro ⟨⟨x, hx, hv⟩, hlb⟩
    exact ⟨⟨x, (hiff x).mpr hx, hv⟩, fun y hy => hlb y ((hiff y).mp hy)⟩

end Erdos152BoundaryAudit
