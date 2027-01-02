-- Erdos769CubeCutoffOddDimCore.lean — Pure-Init (<=150 lines, 0-import, 0-decide)
namespace Erdos769CubeCutoffCore

def denseBase (n : Nat) : Nat := (49 * n + 99) / 100
def fourBlockCount (M : Nat) : Nat :=
  M + (M - M / 2) + (M - (2 * M) / 3) + (M - (3 * M) / 4)

inductive SubClosure (gen : Nat → Prop) : Nat → Prop
  | base_one : SubClosure gen 1
  | step_sub {k d : Nat} : SubClosure gen k → gen d → SubClosure gen (k + d)

theorem dim_zero_no_cutoff_knockout {k : Nat}
    (hk : SubClosure (fun d => ∃ m, 1 ≤ m ∧ d = m ^ 0 - 1) k) : k = 1 := by
  induction hk with
  | base_one => rfl
  | step_sub _ hd ih => rcases hd with ⟨m, _, rfl⟩; have hz : m ^ 0 - 1 = 0 := rfl; omega

theorem odd_bases_parity_obstruction_knockout {k : Nat}
    (hk : SubClosure (fun d => d % 2 = 0) k) : k % 2 = 1 := by
  induction hk with
  | base_one => rfl
  | step_sub _ hd ih => omega

theorem subClosure_add_mul {gen : Nat → Prop} {a w : Nat}
    (ha : gen a) (hw : SubClosure gen w) : ∀ q, SubClosure gen (w + a * q)
  | 0 => by simp [hw]
  | q + 1 => by
    have hstep := SubClosure.step_sub (subClosure_add_mul ha hw q) ha
    have heq : w + a * q + a = w + a * (q + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
    exact heq ▸ hstep

theorem brauer_complete_residues_conductor {gen : Nat → Prop} {a R : Nat}
    (ha0 : 0 < a) (ha : gen a)
    (hres : ∀ r, r < a → ∃ w, w ≤ R ∧ w % a = r ∧ SubClosure gen w) :
    ∀ N, R ≤ N → SubClosure gen N := by
  intro N hRN
  obtain ⟨w, hwR, hwmod, hwS⟩ := hres (N % a) (Nat.mod_lt N ha0)
  have hdivN := Nat.div_add_mod N a; have hdivW := Nat.div_add_mod w a
  have hq_le : w / a ≤ N / a := Nat.le_of_mul_le_mul_left (by omega : a * (w / a) ≤ a * (N / a)) ha0
  have hdiff : a * (N / a - w / a) = a * (N / a) - a * (w / a) := Nat.mul_sub a (N / a) (w / a)
  have hN_eq : w + a * (N / a - w / a) = N := by omega
  exact hN_eq ▸ subClosure_add_mul ha hwS (N / a - w / a)

theorem odd_proper_divisor_le_third {n g q : Nat}
    (hnodd : n % 2 = 1) (hfac : g * q = n) (hlt : g < n) : 3 * g ≤ n := by
  have hq3 : 3 ≤ q := by
    by_cases h0 : q = 0
    · subst h0; simp at hfac; omega
    · by_cases h1 : q = 1
      · subst h1; simp at hfac; omega
      · by_cases h2 : q = 2
        · subst h2; omega
        · omega
  calc 3 * g = g * 3 := Nat.mul_comm 3 g
    _ ≤ g * q := Nat.mul_le_mul_left g hq3
    _ = n := hfac

theorem odd_dim_gcd_jump_to_two_n {n g p q k : Nat}
    (hn : 201 ≤ n) (hnodd : n % 2 = 1) (hMg : denseBase n ≤ g)
    (hgn : g * q = n) (hgp : p - 1 = g * k) (hp_odd : p % 2 = 1) (hp_gt : denseBase n < p) :
    g = n ∧ 2 * n + 1 ≤ p := by
  have h3M : n < 3 * denseBase n := by simp [denseBase]; omega
  have hgn_le : g ≤ n := by
    by_cases hq0 : q = 0
    · subst hq0; simp at hgn; omega
    · calc g = g * 1 := (Nat.mul_one g).symm
        _ ≤ g * q := Nat.mul_le_mul_left g (by omega)
        _ = n := hgn
  have hgeq : g = n := by
    by_cases hlt : g < n
    · have h3g := odd_proper_divisor_le_third hnodd hgn hlt; omega
    · omega
  rw [hgeq] at hgp
  have hk2 : 2 ≤ k := by
    by_cases hk0 : k = 0
    · subst hk0; simp at hgp; simp [denseBase] at hp_gt; omega
    · by_cases hk1 : k = 1
      · subst hk1; simp at hgp; omega
      · omega
  have hnk : 2 * n ≤ n * k := by
    calc 2 * n = n * 2 := Nat.mul_comm 2 n
      _ ≤ n * k := Nat.mul_le_mul_left n hk2
  exact ⟨hgeq, by omega⟩

theorem even_dim_half_divisor_jump_knockout :
    ∃ n g p, 201 ≤ n ∧ n % 2 = 0 ∧ denseBase n ≤ g ∧ g ∣ n ∧ g < n ∧
      g ∣ (p - 1) ∧ p % 2 = 1 ∧ p ≤ 2 * n :=
  ⟨204, 102, 103, by omega, rfl, by simp [denseBase], ⟨2, rfl⟩, by omega, ⟨1, rfl⟩, rfl, by omega⟩

theorem fourBlock_disjoint_and_exceeds_n {n : Nat} (hn : 201 ≤ n) :
    let M := denseBase n
    M < 2 * (M / 2 + 1) ∧ 2 * M < 3 * ((2 * M) / 3 + 1) ∧
    3 * M < 4 * ((3 * M) / 4 + 1) ∧ 4 * M < 2 * n ∧ n < fourBlockCount M := by
  simp only [denseBase, fourBlockCount]; omega

theorem pow_le_pow_left_nat {a b : Nat} (h : a ≤ b) : ∀ m, a ^ m ≤ b ^ m
  | 0 => Nat.le_refl 1
  | m + 1 => Nat.mul_le_mul (pow_le_pow_left_nat h m) h

theorem mul_pow_nat (a b : Nat) : ∀ m, (a * b) ^ m = a ^ m * b ^ m
  | 0 => rfl
  | m + 1 => by simp only [Nat.pow_succ]; rw [mul_pow_nat a b m]; ac_rfl

theorem denseBase_cross_bound {n : Nat} (hn : 201 ≤ n) : 200 * denseBase n ≤ 99 * n := by
  simp [denseBase]; omega

theorem erdos769_exponential_sub_nn_bound {n : Nat} (hn : 201 ≤ n) :
    100 ^ n * (2 ^ n * (denseBase n) ^ n) ≤ 99 ^ n * n ^ n := by
  calc 100 ^ n * (2 ^ n * (denseBase n) ^ n)
      = (100 ^ n * 2 ^ n) * (denseBase n) ^ n := by ac_rfl
    _ = (100 * 2) ^ n * (denseBase n) ^ n := by rw [← mul_pow_nat 100 2 n]
    _ = (200 * denseBase n) ^ n := by rw [← mul_pow_nat 200 (denseBase n) n]
    _ ≤ (99 * n) ^ n := pow_le_pow_left_nat (denseBase_cross_bound hn) n
    _ = 99 ^ n * n ^ n := mul_pow_nat 99 n n

theorem erdos769_linear_lower_bound_disproof {A B n c : Nat}
    (h_exp : B * (n * 2 ^ n * (denseBase n) ^ n + 2) < A * n ^ n)
    (hc : c ≤ n * 2 ^ n * (denseBase n) ^ n + 2) : ¬ (A * n ^ n ≤ B * c) := by
  have hBc : B * c ≤ B * (n * 2 ^ n * (denseBase n) ^ n + 2) := Nat.mul_le_mul_left B hc
  omega

end Erdos769CubeCutoffCore
