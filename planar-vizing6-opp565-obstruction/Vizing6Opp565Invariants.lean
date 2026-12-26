-- Pure-Init Lean 4 formal verification of the algebraic & parity invariants
-- underlying Proposition 1, Theorem 1 (Kempe mm-invariance at arbitrary depth,
-- even-order D<=2 parity obstruction, and degree-1 / internal-component peeling),
-- and the conditional n >= 72 (C_{140}^*) bound for Planar Vizing (Delta = 6).
-- Author: Alp Albayrak (AlpLab, 2026) | License: MIT
set_option autoImplicit false
set_option warningAsError true

namespace Vizing6Opp565Audit

/-- XOR parity of a Boolean vector of length `m`. -/
def vecParity : {m : Nat} → (Fin m → Bool) → Bool
  | 0, _ => false
  | m + 1, f => xor (f ⟨0, Nat.zero_lt_succ m⟩) (vecParity (fun i : Fin m => f i.succ))

/-- Pointwise XOR of two Boolean vectors. -/
def vecXor {m : Nat} (f g : Fin m → Bool) : Fin m → Bool :=
  fun i => xor (f i) (g i)

theorem xor_four_swap (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- `vecParity` is a homomorphism from `((Fin m → Bool), vecXor)` to `(Bool, xor)`. -/
theorem vecParity_xor : ∀ {m : Nat} (f g : Fin m → Bool),
    vecParity (vecXor f g) = xor (vecParity f) (vecParity g)
  | 0, _, _ => rfl
  | m + 1, f, g => by
    change xor (xor (f ⟨0, Nat.zero_lt_succ m⟩) (g ⟨0, Nat.zero_lt_succ m⟩))
      (vecParity (vecXor (fun i : Fin m => f i.succ) (fun i : Fin m => g i.succ))) = _
    rw [vecParity_xor (fun i : Fin m => f i.succ) (fun i : Fin m => g i.succ)]
    exact xor_four_swap _ _ _ _

/-- Even-cardinality contribution to `mm(B)` (`1` if parity is `false`/even, `0` if `true`/odd). -/
def evenContrib (p : Bool) : Nat :=
  if p then 0 else 1

/-- Core 2-color Kempe parity-preservation theorem (`decide`-free, arbitrary boundary size `m`):
    Swapping two colors `ca, cb` on any allowed Kempe matching-component union `u`
    preserves their total even-cardinality mismatch count. -/
theorem two_color_kempe_mm_invariant {m : Nat} (ca cb u : Fin m → Bool)
    (h_allowed : vecParity (vecXor ca cb) = false → vecParity u = false) :
    evenContrib (vecParity (vecXor ca u)) + evenContrib (vecParity (vecXor cb u)) =
      evenContrib (vecParity ca) + evenContrib (vecParity cb) := by
  rw [vecParity_xor ca u, vecParity_xor cb u]
  rw [vecParity_xor ca cb] at h_allowed
  cases hca : vecParity ca <;> cases hcb : vecParity cb <;> cases hu : vecParity u
  all_goals simp_all [evenContrib]

/-- One Kempe swap applied to distinct colors `a != b` of a 6-color boundary state `(c0..c5)`. -/
def kempeSwap6 {m : Nat} (cols : Fin 6 → Fin m → Bool) (a b : Fin 6) (u : Fin m → Bool) :
    Fin 6 → Fin m → Bool :=
  fun c => if c = a ∨ c = b then vecXor (cols c) u else cols c

/-- Full 6-color `mm(B)` count on an `m`-slot boundary. -/
def mm6 {m : Nat} (cols : Fin 6 → Fin m → Bool) : Nat :=
  evenContrib (vecParity (cols 0)) +
  evenContrib (vecParity (cols 1)) +
  evenContrib (vecParity (cols 2)) +
  evenContrib (vecParity (cols 3)) +
  evenContrib (vecParity (cols 4)) +
  evenContrib (vecParity (cols 5))

/-- Every single allowed Kempe swap on any distinct color pair `a != b` in `Fin 6`
    leaves `mm6` invariant, for ANY boundary size `m : Nat` (`decide`-free). -/
theorem kempeSwap6_mm6_invariant {m : Nat} (cols : Fin 6 → Fin m → Bool)
    (a b : Fin 6) (hab : a ≠ b) (u : Fin m → Bool)
    (h_allowed : vecParity (vecXor (cols a) (cols b)) = false → vecParity u = false) :
    mm6 (kempeSwap6 cols a b u) = mm6 cols := by
  have h2 := two_color_kempe_mm_invariant (cols a) (cols b) u h_allowed
  rcases a with ⟨av, ha⟩
  rcases b with ⟨bv, hb⟩
  have hav : av = 0 ∨ av = 1 ∨ av = 2 ∨ av = 3 ∨ av = 4 ∨ av = 5 := by omega
  have hbv : bv = 0 ∨ bv = 1 ∨ bv = 2 ∨ bv = 3 ∨ bv = 4 ∨ bv = 5 := by omega
  rcases hav with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hbv with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (first | exact absurd rfl hab | (dsimp [mm6, kempeSwap6] at *; omega))

/-- Witnessed multi-step sequence of allowed 6-color Kempe swaps of arbitrary depth `h`. -/
inductive AllowedKempeReachable {m : Nat} :
    (Fin 6 → Fin m → Bool) → (Fin 6 → Fin m → Bool) → Prop
  | refl (cols : Fin 6 → Fin m → Bool) : AllowedKempeReachable cols cols
  | step {c1 c2 : Fin 6 → Fin m → Bool} (a b : Fin 6) (hab : a ≠ b) (u : Fin m → Bool)
      (h_allowed : vecParity (vecXor (c2 a) (c2 b)) = false → vecParity u = false)
      (h_prev : AllowedKempeReachable c1 c2) :
      AllowedKempeReachable c1 (kempeSwap6 c2 a b u)

/-- Arbitrary-depth Kempe-closure invariance: every state reachable in arbitrarily
    many allowed Kempe swaps at ANY depth `h >= 0` preserves `mm6`. -/
theorem allowedKempeReachable_mm6_eq {m : Nat} {c1 c2 : Fin 6 → Fin m → Bool}
    (h : AllowedKempeReachable c1 c2) : mm6 c2 = mm6 c1 := by
  induction h with
  | refl => rfl
  | step a b hab u h_all _ ih =>
    rw [kempeSwap6_mm6_invariant _ a b hab u h_all, ih]

theorem kempe_closure_disjoint_from_mm_ge_4 {m : Nat} {c_init c_reach : Fin 6 → Fin m → Bool}
    (h_g0 : mm6 c_init ≤ 2) (h_reach : AllowedKempeReachable c_init c_reach) :
    ¬ (4 ≤ mm6 c_reach) := by
  have heq := allowedKempeReachable_mm6_eq h_reach
  omega

theorem single_color_even_or_missing (h m : Nat) (hp : (h + m) % 2 = 0) :
    1 ≤ (if h % 2 = 0 then 1 else 0) + m := by
  by_cases hh : h % 2 = 0
  · simp [hh]
  · have hm : 1 ≤ m := by omega
    omega

/-- Even-order low-deficit (`D(C') <= 2`) parity obstruction:
    If `|V'|` is even and `h_c + m_c ≡ |V'| ≡ 0 (mod 2)` for all `c in 0..5`
    with `m0 + m1 + m2 + m3 + m4 + m5 <= 2`, then `mm >= 4`. -/
theorem even_order_low_deficit_forces_mm_ge_4
    (vp h0 h1 h2 h3 h4 h5 m0 m1 m2 m3 m4 m5 : Nat)
    (h_even : vp % 2 = 0)
    (hp0 : (h0 + m0) % 2 = vp % 2) (hp1 : (h1 + m1) % 2 = vp % 2)
    (hp2 : (h2 + m2) % 2 = vp % 2) (hp3 : (h3 + m3) % 2 = vp % 2)
    (hp4 : (h4 + m4) % 2 = vp % 2) (hp5 : (h5 + m5) % 2 = vp % 2)
    (h_def : m0 + m1 + m2 + m3 + m4 + m5 ≤ 2) :
    4 ≤ (if h0 % 2 = 0 then 1 else 0) + (if h1 % 2 = 0 then 1 else 0) +
        (if h2 % 2 = 0 then 1 else 0) + (if h3 % 2 = 0 then 1 else 0) +
        (if h4 % 2 = 0 then 1 else 0) + (if h5 % 2 = 0 then 1 else 0) := by
  have q0 := single_color_even_or_missing h0 m0 (by omega)
  have q1 := single_color_even_or_missing h1 m1 (by omega)
  have q2 := single_color_even_or_missing h2 m2 (by omega)
  have q3 := single_color_even_or_missing h3 m3 (by omega)
  have q4 := single_color_even_or_missing h4 m4 (by omega)
  have q5 := single_color_even_or_missing h5 m5 (by omega)
  omega

/-- Step 1 & Step 2 reduction arithmetic. -/
theorem step1_pendant_free_color (bu du : Nat) (h_cap : bu + du ≤ 6) (h_pos : 1 ≤ du) :
    1 ≤ 6 - (bu + (du - 1)) := by
  omega

theorem step2_pure_internal_vizing_le_6 (v_tot kp vk delta_k : Nat)
    (hv : v_tot ≤ 10) (hkp : 4 ≤ kp) (h_sub : vk + kp ≤ v_tot)
    (h_pos : 1 ≤ vk) (h_simple : delta_k ≤ vk - 1) :
    delta_k + 1 ≤ 6 := by
  omega

/-- Proposition 1 Case (i) & Case (ii) boundary degree-sum descent invariants. -/
theorem prop1_case1_boundary_sum (du dv dw dz : Nat)
    (h_du : du = 3) (h_sum : du + dv + dw ≤ 12) (h_dz : dz ≤ 6)
    (hdv : 3 ≤ dv) (hdw : 3 ≤ dw) (hdz_lo : 1 ≤ dz) :
    (dz - 1) + (dv - 1) + (dw - 1) ≤ 12 := by
  omega

theorem prop1_case2_descent (da db dc k : Nat)
    (hda5 : 5 ≤ da) (hda6 : da ≤ 6)
    (hdb5 : 5 ≤ db) (hdb6 : db ≤ 6)
    (hdc5 : 5 ≤ dc) (hdc6 : dc ≤ 6)
    (hk : 4 ≤ k) :
    (da - 2) + (db - 2) + (dc - 2) ≤ 12 ∧ 1 ≤ k - 3 := by
  omega

/-- Conditional fullerene-dual order bound (`n >= 72`, `f >= 140`, i.e., `C_{140}^*`). -/
theorem conditional_c140_dual_bound (v5 v6 e56 : Nat)
    (hv5 : v5 = 12) (hipr : e56 = 5 * v5) (hd5_le1 : e56 ≤ v6) :
    72 ≤ v5 + v6 ∧ 140 ≤ 2 * (v5 + v6) - 4 := by
  omega

end Vizing6Opp565Audit
