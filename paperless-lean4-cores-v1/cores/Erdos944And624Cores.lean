/- Erdos944And624CoreCores.lean: Pure-Init (0 imports/sorry/decide) Frohman Cores & Gate-3 Bridge
   1. Erdos #944: miraleung/formal-conjectures-proofs/erdos-944 (PALOMAR-2026-12-09-000057, 9744 lines)
      + Gate-3 bridge to Erdos #111/#74 bipartiteDistance + k=3 & complete-join knockouts.
   2. Erdos #624: Howe-Huffman-Kohlmeyer-Kruer (PALOMAR-2026-12-07-000016) F_2^d subset-XOR core. -/
namespace Erdos944And624Core

structure SGraph (V : Type) where
  adj : V → V → Prop
  symm : ∀ u v, adj u v → adj v u
  loopless : ∀ v, ¬ adj v v

def Colorable {V : Type} (G : SGraph V) (k : Nat) : Prop :=
  ∃ c : V → Fin k, ∀ u v, G.adj u v → c u ≠ c v

def PuncturedColorable {V : Type} (G : SGraph V) (k1 : Nat) : Prop :=
  ∀ w : V, ∃ c : V → Fin k1, ∀ u v, u ≠ w → v ≠ w → G.adj u v → c u ≠ c v

def CoversMono {V : Type} (G : SGraph V) (k1 : Nat) (c : V → Fin k1) (E : List (V × V)) : Prop :=
  ∀ u v, G.adj u v → c u = c v → (u, v) ∈ E ∨ (v, u) ∈ E

def EdgeDeletedColorable {V : Type} (G : SGraph V) (k1 : Nat) (E : List (V × V)) : Prop :=
  ∃ c : V → Fin k1, CoversMono G k1 c E

theorem erdos944_two_step_defect_sandwich {V : Type} (G : SGraph V) (k1 r : Nat)
    (hPunc : PuncturedColorable G k1)
    (hDefect : ∀ (c : V → Fin k1) (E : List (V × V)), CoversMono G k1 c E → r < E.length) :
    PuncturedColorable G k1 ∧ ¬ Colorable G k1 ∧
    (∀ E : List (V × V), E.length ≤ r → ¬ EdgeDeletedColorable G k1 E) := by
  refine ⟨hPunc, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    have hcov : CoversMono G k1 c [] := fun u v huv heq => absurd heq (hc u v huv)
    have hlt := hDefect c [] hcov; simp at hlt
  · intro E hlen ⟨c, hc⟩; have hlt := hDefect c E hc; omega

def oddCycleNext (m i : Nat) : Nat := if i + 1 = 2 * m + 3 then 0 else i + 1

theorem erdos944_k3_odd_cycle_single_edge_knockout (m : Nat) :
    (¬ ∃ c : Nat → Bool, ∀ i < 2 * m + 3, c i ≠ c (oddCycleNext m i)) ∧
    (∃ c : Nat → Bool, ∀ i < 2 * m + 2, c i ≠ c (i + 1)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hc⟩
    have hstep : ∀ j ≤ m + 1, c (2 * j) = c 0 := by
      intro j; induction j with
      | zero => intro _; rfl
      | succ t ih =>
          intro ht; have h1 := hc (2 * t) (by omega); have h2 := hc (2 * t + 1) (by omega)
          have hn1 : oddCycleNext m (2 * t) = 2 * t + 1 := by unfold oddCycleNext; split <;> omega
          have hn2 : oddCycleNext m (2 * t + 1) = 2 * (t + 1) := by unfold oddCycleNext; split <;> omega
          rw [hn1] at h1; rw [hn2] at h2
          have heq : c (2 * (t + 1)) = c (2 * t) := by
            cases h0 : c (2 * t) <;> cases hmid : c (2 * t + 1) <;> cases htop : c (2 * (t + 1)) <;>
              first | rfl | (rw [h0, hmid] at h1; exact absurd rfl h1) | (rw [hmid, htop] at h2; exact absurd rfl h2)
          exact heq.trans (ih (by omega))
    have hend := hstep (m + 1) (Nat.le_refl _); have hlast := hc (2 * m + 2) (by omega)
    have hwrap : oddCycleNext m (2 * m + 2) = 0 := by unfold oddCycleNext; split <;> omega
    rw [hwrap] at hlast; rw [show 2 * (m + 1) = 2 * m + 2 by omega] at hend; exact hlast hend
  · refine ⟨fun i => i % 2 == 1, ?_⟩; intro i _; dsimp; by_cases hodd : i % 2 = 1
    · rw [beq_iff_eq.mpr hodd, beq_false_of_ne (by omega : (i + 1) % 2 ≠ 1)]; intro h; injection h
    · rw [beq_false_of_ne hodd, beq_iff_eq.mpr (by omega : (i + 1) % 2 = 1)]; intro h; injection h

def joinMinusOneEdgeAdj {V1 V2 : Type} (G1 : SGraph V1) (G2 : SGraph V2) (u1 : V1) (u2 : V2) :
    Sum V1 V2 → Sum V1 V2 → Prop
  | Sum.inl x, Sum.inl y => G1.adj x y | Sum.inr x, Sum.inr y => G2.adj x y
  | Sum.inl x, Sum.inr y => ¬ (x = u1 ∧ y = u2) | Sum.inr y, Sum.inl x => ¬ (x = u1 ∧ y = u2)

theorem complete_join_single_cross_edge_critical_knockout {V1 V2 : Type} [DecidableEq V1] [DecidableEq V2]
    (G1 : SGraph V1) (G2 : SGraph V2) (k1 k2 : Nat) (u1 : V1) (u2 : V2)
    (c1 : V1 → Fin k1) (hc1 : ∀ x y, x ≠ u1 → y ≠ u1 → G1.adj x y → c1 x ≠ c1 y)
    (c2 : V2 → Fin k2) (hc2 : ∀ x y, x ≠ u2 → y ≠ u2 → G2.adj x y → c2 x ≠ c2 y) :
    ∃ c : Sum V1 V2 → Fin (k1 + k2 + 1),
      ∀ a b, joinMinusOneEdgeAdj G1 G2 u1 u2 a b → c a ≠ c b := by
  let col : Sum V1 V2 → Fin (k1 + k2 + 1)
    | Sum.inl x => if x = u1 then ⟨k1 + k2, by omega⟩ else ⟨(c1 x).1, by have := (c1 x).2; omega⟩
    | Sum.inr y => if y = u2 then ⟨k1 + k2, by omega⟩ else ⟨k1 + (c2 y).1, by have := (c2 y).2; omega⟩
  refine ⟨col, ?_⟩; intro a b hab; cases a with
  | inl x => cases b with
    | inl x' =>
      dsimp [col, joinMinusOneEdgeAdj] at hab ⊢; by_cases hx : x = u1 <;> by_cases hx' : x' = u1
      · rw [hx, hx'] at hab; exact absurd hab (G1.loopless u1)
      · simp only [hx, hx', ↓reduceIte]; intro h; injection h; have := (c1 x').2; omega
      · simp only [hx, hx', ↓reduceIte]; intro h; injection h; have := (c1 x).2; omega
      · simp only [hx, hx', ↓reduceIte]; intro h; injection h with hv; exact hc1 x x' hx hx' hab (Fin.ext hv)
    | inr y =>
      dsimp [col, joinMinusOneEdgeAdj] at hab ⊢; by_cases hx : x = u1 <;> by_cases hy : y = u2
      · exfalso; exact hab ⟨hx, hy⟩
      · simp only [hx, hy, ↓reduceIte]; intro h; injection h; have := (c2 y).2; omega
      · simp only [hx, hy, ↓reduceIte]; intro h; injection h; have := (c1 x).2; omega
      · simp only [hx, hy, ↓reduceIte]; intro h; injection h; have := (c1 x).2; omega
  | inr y => cases b with
    | inl x =>
      dsimp [col, joinMinusOneEdgeAdj] at hab ⊢; by_cases hy : y = u2 <;> by_cases hx : x = u1
      · exfalso; exact hab ⟨hx, hy⟩
      · simp only [hy, hx, ↓reduceIte]; intro h; injection h; have := (c1 x).2; omega
      · simp only [hy, hx, ↓reduceIte]; intro h; injection h; have := (c2 y).2; omega
      · simp only [hy, hx, ↓reduceIte]; intro h; injection h; have := (c1 x).2; omega
    | inr y' =>
      dsimp [col, joinMinusOneEdgeAdj] at hab ⊢; by_cases hy : y = u2 <;> by_cases hy' : y' = u2
      · rw [hy, hy'] at hab; exact absurd hab (G2.loopless u2)
      · simp only [hy, hy', ↓reduceIte]; intro h; injection h; have := (c2 y').2; omega
      · simp only [hy, hy', ↓reduceIte]; intro h; injection h; have := (c2 y).2; omega
      · simp only [hy, hy', ↓reduceIte]; intro h; injection h with hv; exact hc2 y y' hy hy' hab (Fin.ext (by omega))

def swapVal (a b z : Nat) : Nat := if z = a then b else if z = b then a else z

theorem swapVal_invol (a b z : Nat) : swapVal a b (swapVal a b z) = z := by
  unfold swapVal; by_cases h1 : z = a <;> by_cases h2 : z = b <;> simp [h1, h2] <;> omega

theorem erdos624_pigeonhole_below_capacity_knockout :
    ∀ (m n : Nat) (g : Nat → Nat), m < n → ∃ y < n, ∀ i < m, g i ≠ y
  | 0, n, _, hlt => ⟨0, hlt, fun _ hi => absurd hi (by omega)⟩
  | m + 1, n, g, hlt => by
      by_cases hgm : n ≤ g m
      · rcases erdos624_pigeonhole_below_capacity_knockout m n g (by omega) with ⟨y, hy, hall⟩
        refine ⟨y, hy, fun i hi => ?_⟩
        by_cases htop : i = m; · subst htop; omega
        · exact hall i (by omega)
      · rcases erdos624_pigeonhole_below_capacity_knockout m (n - 1)
            (fun i => swapVal (n - 1) (g m) (g i)) (by omega) with ⟨y', hy', hall⟩
        refine ⟨swapVal (n - 1) (g m) y', ?_, ?_⟩
        · unfold swapVal; split; · rename_i h1; omega
          · split <;> omega
        · intro i hi; by_cases htop : i = m
          · subst htop; unfold swapVal; split; · rename_i h1; omega
            · split; · rename_i h1 h2; omega
              · rename_i h1 h2; exact fun h => h2 h.symm
          · intro heq; have hsw := congrArg (swapVal (n - 1) (g m)) heq
            rw [swapVal_invol] at hsw; exact hall i (by omega) hsw

def xorPrefix (mask : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => false
  | r + 1, k => Bool.xor (xorPrefix mask r k) (if mask r && (r == k) then true else false)

theorem xorPrefix_below (mask : Nat → Bool) : ∀ r k, r ≤ k → xorPrefix mask r k = false
  | 0, _, _ => rfl
  | r + 1, k, hle => by
      have hne : (r == k) = false := beq_false_of_ne (by omega)
      dsimp [xorPrefix]; rw [xorPrefix_below mask r k (by omega), hne]; simp

theorem erdos624_f2_basis_subset_xor_surjective (target : Nat → Bool) :
    ∀ r k, k < r → xorPrefix target r k = target k
  | 0, _, hk => absurd hk (by omega)
  | r + 1, k, hk => by
      by_cases htop : k = r
      · subst htop; dsimp [xorPrefix]; rw [xorPrefix_below target k k (Nat.le_refl k)]; cases target k <;> simp
      · have hne : (r == k) = false := beq_false_of_ne (by omega)
        dsimp [xorPrefix]; rw [erdos624_f2_basis_subset_xor_surjective target r k (by omega), hne]; cases target k <;> simp

end Erdos944And624Core
