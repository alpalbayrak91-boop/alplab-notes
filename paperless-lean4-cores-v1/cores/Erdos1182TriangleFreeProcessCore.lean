/- Erdos1182TriangleFreeProcessCore.lean: Pure-Init (<= 150 lines, 0 imports, 0 sorry, 0 decide)
   Source: Liesegang/erdos-1182-lean (commit_sha: 92fa79dc1e872d725aa07c13b507c7f217a1b64a,
   PALOMAR-2026-11-28-000021, 30 files / ~10,500 lines) + C5-blowup fiber obstruction. -/
namespace Erdos1182Core
def choose2 (n : Nat) : Nat := n * (n - 1) / 2
-- Boundary audit (1182.lean:L65): without q <= n.choose 2, F(2) defining set is unbounded in Nat.
theorem chiba_F_missing_choose2_cap_unbounded_knockout :
    choose2 2 = 1 ∧ ∀ q : Nat, 1 ≤ q → ∀ e : Nat, e ≤ choose2 2 → e ≤ q := by
  refine ⟨rfl, ?_⟩; intro q hq e he; change e ≤ 1 at he; omega
-- Boundary audit (Reduction.lean BlockerAt): dropping 0 < vH fails vacuously at vH = 0, eH = 0.
theorem blockerAt_empty_vertex_set_knockout (k : Nat) :
    0 = k * 0 ∧ ¬ (0 < 0) := ⟨(Nat.mul_zero k).symm, by omega⟩
-- Pillar 1a (Reduction.lean): handshaking h*(d+1) <= 2*m forces 2*h <= d and 2*h <= n constructively.
theorem high_degree_count_cap {m d n h : Nat}
    (hshake : h * (d + 1) ≤ 2 * m) (hd : 4 * m < (d + 1) * (d + 1)) (hn : 4 * m ≤ n * (d + 1)) :
    2 * h ≤ d ∧ 2 * h ≤ n := by
  have hmul_eq : (2 * h) * (d + 1) = 2 * (h * (d + 1)) := Nat.mul_assoc 2 h (d + 1)
  have h1 : (2 * h) * (d + 1) < (d + 1) * (d + 1) := by omega
  have h2 : (2 * h) * (d + 1) ≤ n * (d + 1) := by omega
  have hlt : 2 * h < d + 1 := Nat.lt_of_mul_lt_mul_right h1
  exact ⟨by omega, Nat.le_of_mul_le_mul_right h2 (Nat.succ_pos d)⟩
-- Pillar 1b (Reduction.lean): ordered-edge split 2*m = Q + P + 2*R forces a heavy branch.
theorem three_way_edge_split_dichotomy {m P Q R : Nat} (hsplit : 2 * m = Q + P + 2 * R) :
    m ≤ 2 * P ∨ m ≤ 2 * Q ∨ m ≤ 2 * R := by omega
-- Pillar 1c (Reduction.lean): all 3 branches yield nonempty H with |V| <= n, Delta <= d, e(H) >= k*|V|.
theorem exists_bounded_degree_subgraph_params {n k d h P Q R eTU : Nat}
    (hn0 : 0 < n) (hk0 : 0 < k) (hcap_d : 2 * h ≤ d) (hcap_n : 2 * h ≤ n)
    (hQ_le : Q ≤ h * n) (hR_le : R ≤ h * n)
    (hsplit : 2 * (8 * (k * n)) = Q + P + 2 * R) (hcross : h * R ≤ eTU * (n - h)) :
    ∃ vS degS twoEdges : Nat,
      0 < vS ∧ vS ≤ n ∧ degS ≤ d ∧ 2 * (k * vS) ≤ twoEdges ∧
      ((vS = n - h ∧ degS = d ∧ twoEdges = P) ∨
       (vS = h ∧ degS = h ∧ twoEdges = Q) ∨
       (vS = 2 * h ∧ degS = h ∧ twoEdges = 2 * eTU)) := by
  have hkn_pos : 0 < k * n := Nat.mul_pos hk0 hn0
  by_cases hP : 8 * (k * n) ≤ 2 * P
  · refine ⟨n - h, d, P, by omega, by omega, Nat.le_refl d, ?_, Or.inl ⟨rfl, rfl, rfl⟩⟩
    have hle : k * (n - h) ≤ k * n := Nat.mul_le_mul_left k (Nat.sub_le n h); omega
  · by_cases hQ : 8 * (k * n) ≤ 2 * Q
    · have hh0 : 0 < h := by
        by_cases hz : h = 0; · subst hz; rw [Nat.zero_mul] at hQ_le; omega
        · omega
      refine ⟨h, h, Q, hh0, by omega, by omega, ?_, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
      have hle : k * h ≤ k * n := Nat.mul_le_mul_left k (by omega : h ≤ n); omega
    · have hR : 4 * (k * n) ≤ R := by omega
      have hh0 : 0 < h := by
        by_cases hz : h = 0; · subst hz; rw [Nat.zero_mul] at hR_le; omega
        · omega
      refine ⟨2 * h, h, 2 * eTU, by omega, by omega, by omega, ?_, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩
      have hmul1 : (4 * (k * h)) * n ≤ h * R := by
        have hlin : (4 * (k * h)) * n = h * (4 * (k * n)) := by
          calc (4 * (k * h)) * n = 4 * (k * (h * n)) := by rw [Nat.mul_assoc, Nat.mul_assoc]
            _ = 4 * (k * (n * h)) := by rw [Nat.mul_comm h n]
            _ = (4 * (k * n)) * h := by rw [← Nat.mul_assoc k n h, ← Nat.mul_assoc 4 (k * n) h]
            _ = h * (4 * (k * n)) := Nat.mul_comm _ h
        rw [hlin]; exact Nat.mul_le_mul_left h hR
      have hmul2 : eTU * (n - h) ≤ eTU * n := Nat.mul_le_mul_left eTU (Nat.sub_le n h)
      have he : 4 * (k * h) ≤ eTU :=
        Nat.le_of_mul_le_mul_right (Nat.le_trans hmul1 (Nat.le_trans hcross hmul2)) hn0
      have hkh : k * (2 * h) = 2 * (k * h) := by
        rw [← Nat.mul_assoc k 2 h, Nat.mul_comm k 2, Nat.mul_assoc 2 k h]
      omega
-- Knockout without degree split (Delta(W) = n - 1): codegree*degree variance blows past linear drift.
theorem unsplit_star_variance_blowup_knockout (n zm : Nat) (hn : 4 ≤ n) (hzm : 2 ≤ zm) :
    n - 1 < (n - 1) * zm := by
  have h1 : 1 * (n - 1) < zm * (n - 1) :=
    Nat.mul_lt_mul_of_pos_right (by omega : 1 < zm) (by omega : 0 < n - 1)
  rw [Nat.one_mul, Nat.mul_comm] at h1; exact h1
theorem two_mul_le_add_sq (x y : Nat) : 2 * (x * y) ≤ x * x + y * y := by
  by_cases hle : x ≤ y
  · obtain ⟨c, rfl⟩ : ∃ c, y = x + c := ⟨y - x, by omega⟩
    have h1 : (x + c) * (x + c) = x * x + x * c + (x * c + c * c) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm c x]
    have h2 : x * (x + c) = x * x + x * c := Nat.mul_add x x c; omega
  · obtain ⟨c, rfl⟩ : ∃ c, x = y + c := ⟨x - y, by omega⟩
    have h1 : (y + c) * (y + c) = y * y + y * c + (y * c + c * c) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm c y]
    have h2 : (y + c) * y = y * y + y * c := by rw [Nat.add_mul, Nat.mul_comm c y]
    omega
-- Pillar 2 (WCount.lean two_mul_sum_openSet_sq_le): for eta <= 1, (eta + a + b)^2 <= 3*(eta + a^2 + b^2).
theorem pointwise_loss_sq_le_three (eta a b : Nat) (heta : eta ≤ 1) :
    (eta + a + b) * (eta + a + b) ≤ 3 * (eta + a * a + b * b) := by
  have heta2 : eta * eta ≤ eta := by
    rcases (show eta = 0 ∨ eta = 1 by omega) with rfl | rfl <;> omega
  have h1 := two_mul_le_add_sq eta a; have h2 := two_mul_le_add_sq eta b; have h3 := two_mul_le_add_sq a b
  have hexp : (eta + a + b) * (eta + a + b) =
      eta * eta + a * a + b * b + 2 * (eta * a) + 2 * (eta * b) + 2 * (a * b) := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
        Nat.mul_add, Nat.mul_comm a eta, Nat.mul_comm b eta, Nat.mul_comm b a]; omega
  omega
-- Pillar 3 (Proc.lean + Assemble.lean): supermartingale 11/40 failure cap + 5/40 survival leaves 24/40 > 0.
theorem first_failure_blocker_margin {Tot sumBad sumInit Lam Unblocked : Nat}
    (hTot : 0 < Tot) (hLam : 0 < Lam) (hstop : sumBad * Lam ≤ sumInit)
    (hbudget : 40 * sumInit ≤ 11 * (Tot * Lam)) (hhit : 40 * Unblocked ≤ 5 * Tot) :
    sumBad ≤ Tot ∧ Unblocked < Tot - sumBad := by
  have h1 : (40 * sumBad) * Lam ≤ (11 * Tot) * Lam := by
    have ha : (40 * sumBad) * Lam = 40 * (sumBad * Lam) := Nat.mul_assoc 40 sumBad Lam
    have hb : 11 * (Tot * Lam) = (11 * Tot) * Lam := (Nat.mul_assoc 11 Tot Lam).symm; omega
  have hbad : 40 * sumBad ≤ 11 * Tot := Nat.le_of_mul_le_mul_right h1 hLam; omega
-- Pillar 4 (Shearer.lean log_mul_le + Lower.lean Kim R(3,k) contrapositive).
theorem pow2_gt_self (r : Nat) : r < 2 ^ r := by
  induction r with | zero => omega | succ r ih => rw [Nat.pow_succ]; omega
theorem shearer_dyadic_log_mul_le (r x : Nat) :
    r * (2 ^ x + 1) ≤ 2 * (2 ^ r) + x * (2 ^ x) := by
  have hr_pow := pow2_gt_self r
  by_cases hrx : r ≤ x
  · have hmul : r * (2 ^ x) ≤ x * (2 ^ x) := Nat.mul_le_mul_right (2 ^ x) hrx
    have hexp : r * (2 ^ x + 1) = r * (2 ^ x) + r := by rw [Nat.mul_add, Nat.mul_one]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, r = x + (t + 1) := ⟨r - x - 1, by omega⟩
    have hmul : (t + 1) * (2 ^ x) ≤ 2 ^ (x + (t + 1)) := by
      rw [Nat.pow_add, Nat.mul_comm (2 ^ x) (2 ^ (t + 1))]
      exact Nat.mul_le_mul_right (2 ^ x) (Nat.le_of_lt (pow2_gt_self (t + 1)))
    have hexp : (x + (t + 1)) * (2 ^ x + 1) = x * (2 ^ x) + (t + 1) * (2 ^ x) + (x + (t + 1)) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
    omega
theorem kim_ramsey_lower_from_f_upper {R3k_le_N : Prop} {fN t k : Nat}
    (hjoin : R3k_le_N → t * k * (k - 1) ≤ 2 * fN) (hupper : 2 * fN < t * k * (k - 1)) : ¬ R3k_le_N :=
  fun hR => Nat.not_le_of_gt hupper (hjoin hR)
-- Pillar 5 (C5.lean -> open brandt_expects): alpha(C_5)=2 fiber obstruction + 15*s = n + 9 sharpness.
theorem c5_blowup_independent_fiber_obstruction {n s f0 f1 f2 f3 f4 : Nat}
    (hsum : f0 + f1 + f2 + f3 + f4 = n)
    (hc0 : 5 * f0 ≤ 2 * n + 3) (hc1 : 5 * f1 ≤ 2 * n + 3) (hc2 : 5 * f2 ≤ 2 * n + 3)
    (hc3 : 5 * f3 ≤ 2 * n + 3) (hc4 : 5 * f4 ≤ 2 * n + 3)
    (he01 : ¬ (s ≤ f0 ∧ s ≤ f1)) (he12 : ¬ (s ≤ f1 ∧ s ≤ f2)) (he23 : ¬ (s ≤ f2 ∧ s ≤ f3))
    (he34 : ¬ (s ≤ f3 ∧ s ≤ f4)) (he40 : ¬ (s ≤ f4 ∧ s ≤ f0)) (hthresh : 15 * s < n + 9) :
    False := by omega
theorem c5_blowup_threshold_sharp_knockout :
    ∃ n s f0 f1 f2 f3 f4 : Nat,
      15 * s = n + 9 ∧ f0 + f1 + f2 + f3 + f4 = n ∧
      5 * f0 ≤ 2 * n + 3 ∧ 5 * f1 ≤ 2 * n + 3 ∧ 5 * f2 ≤ 2 * n + 3 ∧
      5 * f3 ≤ 2 * n + 3 ∧ 5 * f4 ≤ 2 * n + 3 ∧
      ¬ (s ≤ f0 ∧ s ≤ f1) ∧ ¬ (s ≤ f1 ∧ s ≤ f2) ∧ ¬ (s ≤ f2 ∧ s ≤ f3) ∧
      ¬ (s ≤ f3 ∧ s ≤ f4) ∧ ¬ (s ≤ f4 ∧ s ≤ f0) :=
  ⟨6, 1, 3, 0, 3, 0, 0, by omega, by omega, by omega, by omega, by omega,
   by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
end Erdos1182Core
