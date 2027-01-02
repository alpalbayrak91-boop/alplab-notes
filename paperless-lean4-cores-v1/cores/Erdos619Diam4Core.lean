/- Erdos619CoreDiam4Core.lean: Pure-Init (0 imports/sorry/decide) Frohman Core for Erdos #619
   Source: nick-kuhn/erdos-619 (tree_sha:7f65718b8c1019ecc24e6c9a6b04ec4c66a4e26f, 5869 lines)
   + Gate-3 Bridge to Erdos #618 / #134 h_2(H) [EGR98] + CliqueFree3 & Large-Alpha Knockouts. -/
namespace Erdos619Core

def CliqueFree3 {V : Type} (A : V → V → Prop) : Prop := ∀ u v w, A u v → A v w → ¬ A u w
def sumFn (f : Nat → Nat) : Nat → Nat | 0 => 0 | n + 1 => sumFn f n + f n
theorem weighted_or_ge (a1 a2 a3 b1 b2 b3 : Nat) (h : a1 ≤ b1 ∨ a2 ≤ b2 ∨ a3 ≤ b3) :
    a1 * a2 * a3 ≤ a2 * a3 * b1 + a1 * a3 * b2 + a1 * a2 * b3 := by
  rcases h with h1 | h2 | h3
  · have hm := Nat.mul_le_mul_left (a2 * a3) h1; rw [show a2 * a3 * a1 = a1 * a2 * a3 by ac_rfl] at hm; omega
  · have hm := Nat.mul_le_mul_left (a1 * a3) h2; rw [show a1 * a3 * a2 = a1 * a2 * a3 by ac_rfl] at hm; omega
  · have hm := Nat.mul_le_mul_left (a1 * a2) h3; omega
theorem sum_weighted_lower (b1 b2 b3 : Nat → Nat) (a1 a2 a3 : Nat) :
    ∀ M, (∀ w < M, a1 ≤ b1 w ∨ a2 ≤ b2 w ∨ a3 ≤ b3 w) →
      M * (a1 * a2 * a3) ≤ a2 * a3 * sumFn b1 M + a1 * a3 * sumFn b2 M + a1 * a2 * sumFn b3 M
  | 0, _ => by simp [sumFn]
  | M + 1, hall => by
      have ih := sum_weighted_lower b1 b2 b3 a1 a2 a3 M (fun w hw => hall w (by omega))
      have htop := weighted_or_ge a1 a2 a3 (b1 M) (b2 M) (b3 M) (hall M (by omega))
      dsimp [sumFn]; rw [Nat.add_one_mul, Nat.mul_add (a2 * a3), Nat.mul_add (a1 * a3), Nat.mul_add (a1 * a2)]; omega
theorem exists_lt_of_three_scaled_sum_bounds (b1 b2 b3 : Nat → Nat) (a1 a2 a3 M : Nat)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3)
    (h1 : 3 * sumFn b1 M < a1 * M) (h2 : 3 * sumFn b2 M < a2 * M) (h3 : 3 * sumFn b3 M < a3 * M) :
    ∃ w < M, b1 w < a1 ∧ b2 w < a2 ∧ b3 w < a3 := by
  apply Classical.byContradiction; intro hno
  have hall : ∀ w < M, a1 ≤ b1 w ∨ a2 ≤ b2 w ∨ a3 ≤ b3 w := fun w hw => by
    by_cases c1 : b1 w < a1
    · by_cases c2 : b2 w < a2
      · by_cases c3 : b3 w < a3
        · exact False.elim (hno ⟨w, hw, c1, c2, c3⟩)
        · exact Or.inr (Or.inr (by omega))
      · exact Or.inr (Or.inl (by omega))
    · exact Or.inl (by omega)
  have hlo := sum_weighted_lower b1 b2 b3 a1 a2 a3 M hall
  have u1 := Nat.mul_lt_mul_of_pos_left h1 (Nat.mul_pos ha2 ha3)
  have u2 := Nat.mul_lt_mul_of_pos_left h2 (Nat.mul_pos ha1 ha3)
  have u3 := Nat.mul_lt_mul_of_pos_left h3 (Nat.mul_pos ha1 ha2)
  rw [show a2 * a3 * (a1 * M) = M * (a1 * a2 * a3) by ac_rfl, show a2 * a3 * (3 * sumFn b1 M) = 3 * (a2 * a3 * sumFn b1 M) by ac_rfl] at u1
  rw [show a1 * a3 * (a2 * M) = M * (a1 * a2 * a3) by ac_rfl, show a1 * a3 * (3 * sumFn b2 M) = 3 * (a1 * a3 * sumFn b2 M) by ac_rfl] at u2
  rw [show a1 * a2 * (a3 * M) = M * (a1 * a2 * a3) by ac_rfl, show a1 * a2 * (3 * sumFn b3 M) = 3 * (a1 * a2 * sumFn b3 M) by ac_rfl] at u3
  omega

theorem mod_add_small_ne (a x k : Nat) (ha : 3 ≤ a) (hk1 : 1 ≤ k) (hk2 : k ≤ 2) : (x + k) % a ≠ x % a := by
  have hr : x % a < a := Nat.mod_lt x (by omega)
  have hdiv : a * (x / a) + x % a = x := Nat.div_add_mod x a
  by_cases hlt : x % a + k < a
  · have hq : x + k = x % a + k + a * (x / a) := by omega
    rw [hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]; omega
  · have hlt2 : x % a + k - a < a := by omega
    have hq : x + k = (x % a + k - a) + a * (x / a + 1) := by rw [Nat.mul_add]; omega
    rw [hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt2]; omega
def CopyAdj (a : Nat) (G : Nat → Nat → Prop) (u v : Nat) : Prop := u % a = v % a ∧ G (u / a) (v / a)
def PathAdj (u v : Nat) : Prop := u + 1 = v ∨ v + 1 = u
def GluedAdj (a : Nat) (G : Nat → Nat → Prop) (u v : Nat) : Prop := CopyAdj a G u v ∨ PathAdj u v
theorem no_mod_eq_of_pathAdj (a x z : Nat) (ha : 3 ≤ a) (hm : x % a = z % a) (hp : PathAdj x z) : False := by
  rcases hp with rfl | rfl
  · exact mod_add_small_ne a x 1 ha (by omega) (by omega) hm.symm
  · exact mod_add_small_ne a z 1 ha (by omega) (by omega) hm
theorem no_copy_of_two_pathAdj (a : Nat) (G : Nat → Nat → Prop) (x y z : Nat)
    (ha : 3 ≤ a) (hirr : ∀ t, ¬ G t t) (hc : CopyAdj a G x z) (hp1 : PathAdj x y) (hp2 : PathAdj y z) : False := by
  rcases hc with ⟨hm, hg⟩
  by_cases heq : x = z
  · subst heq; exact hirr (x / a) hg
  · have h2 : x + 2 = z ∨ z + 2 = x := by unfold PathAdj at hp1 hp2; omega
    rcases h2 with rfl | rfl
    · exact mod_add_small_ne a x 2 ha (by omega) (by omega) hm.symm
    · exact mod_add_small_ne a z 2 ha (by omega) (by omega) hm
theorem glued_interleaved_path_triangleFree (a : Nat) (G : Nat → Nat → Prop)
    (ha : 3 ≤ a) (hirr : ∀ x, ¬ G x x) (hcf : CliqueFree3 G) : CliqueFree3 (GluedAdj a G) := by
  intro u v w huv hvw huw
  have ps : ∀ p q, PathAdj p q → PathAdj q p := fun p q h => by unfold PathAdj at h ⊢; omega
  rcases huv with hcuv | hpuv <;> rcases hvw with hcvw | hpvw <;> rcases huw with hcuw | hpuw
  · exact hcf (u / a) (v / a) (w / a) hcuv.2 hcvw.2 hcuw.2
  · exact no_mod_eq_of_pathAdj a u w ha (hcuv.1.trans hcvw.1) hpuw
  · exact no_mod_eq_of_pathAdj a v w ha (hcuv.1.symm.trans hcuw.1) hpvw
  · exact no_copy_of_two_pathAdj a G u w v ha hirr hcuv hpuw (ps v w hpvw)
  · exact no_mod_eq_of_pathAdj a u v ha (hcuw.1.trans hcvw.1.symm) hpuv
  · exact no_copy_of_two_pathAdj a G v u w ha hirr hcvw (ps u v hpuv) hpuw
  · exact no_copy_of_two_pathAdj a G u v w ha hirr hcuw hpuv hpvw
  · unfold PathAdj at hpuv hpvw hpuw; omega

theorem triangleFree_supergraph_nhd_indep {V : Type} (G K : V → V → Prop)
    (hsub : ∀ u v, G u v → K u v) (hK : CliqueFree3 K) (z u v : V)
    (hzu : K z u) (hzv : K z v) : ¬ G u v := fun hguv => hK z u v hzu (hsub u v hguv) hzv
theorem erdos618_h2_charging_lower_bound (m d alpha Kclose t : Nat)
    (hcov : m * (m - 1) ≤ 2 * Kclose) (hcap : Kclose ≤ m * d + m * (d * d) + t * (1 + 2 * alpha)) :
    m * (m - 1) ≤ 2 * (m * d + m * (d * d)) + 2 * (t * (1 + 2 * alpha)) := by omega
theorem erdos619_pendant_diam4_charging_bound (m s d alpha F Kclose t : Nat)
    (hforest : m * s ≤ F + t) (hoff : F * (F - 1) ≤ (s * s) * (m + 2 * Kclose))
    (hcap : Kclose ≤ m * d + m * (d * d) + t * (1 + 2 * alpha)) :
    (m * s - t) * (m * s - t - 1) ≤ (s * s) * (m + 2 * (m * d + m * (d * d) + t * (1 + 2 * alpha))) :=
  Nat.le_trans (Nat.mul_le_mul (by omega) (by omega)) (Nat.le_trans hoff (Nat.mul_le_mul_left (s * s) (by omega)))
theorem erdos619_arbitrary_ratio_disproof (k m d alpha F Kclose t : Nat)
    (hforest : m * (2 * (k + 1)) ≤ F + t)
    (hoff : F * (F - 1) ≤ ((2 * (k + 1)) * (2 * (k + 1))) * (m + 2 * Kclose))
    (hcap : Kclose ≤ m * d + m * (d * d) + t * (1 + 2 * alpha))
    (hhost : ((2 * (k + 1)) * (2 * (k + 1))) * (1 + 2 * (d + d * d + (2 * (k + 1)) * (1 + 2 * alpha))) < m) :
    k * (m + m * (2 * (k + 1))) ≤ (k + 1) * t := by
  apply Classical.byContradiction; intro hlt
  have hgap : k * (m + m * (2 * (k + 1))) < (k + 1) * (m * (2 * k + 1)) := by
    have h1 : m + m * (2 * (k + 1)) = m * (2 * k + 3) := by
      rw [show 2 * k + 3 = 1 + 2 * (k + 1) by omega, Nat.mul_add m 1, Nat.mul_one]
    have hpoly : k * (2 * k + 3) < (k + 1) * (2 * k + 1) := by
      rw [Nat.mul_add k (2 * k) 3, Nat.add_mul k 1 (2 * k + 1), Nat.mul_add k (2 * k) 1]; omega
    rw [h1, show k * (m * (2 * k + 3)) = m * (k * (2 * k + 3)) by ac_rfl,
      show (k + 1) * (m * (2 * k + 1)) = m * ((k + 1) * (2 * k + 1)) by ac_rfl]
    exact Nat.mul_lt_mul_of_pos_left hpoly (by omega)
  have ht_lt : t < m * (2 * k + 1) := Nat.lt_of_mul_lt_mul_left (by omega : (k + 1) * t < (k + 1) * (m * (2 * k + 1)))
  have hms : m * (2 * (k + 1)) = m * (2 * k + 1) + m := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
  have hbase := erdos619_pendant_diam4_charging_bound m (2 * (k + 1)) d alpha F Kclose t hforest hoff hcap
  have hlo : (m + 1) * m ≤ (m * (2 * (k + 1)) - t) * (m * (2 * (k + 1)) - t - 1) := Nat.mul_le_mul (by omega) (by omega)
  have ht_le : t * (1 + 2 * alpha) ≤ m * ((2 * (k + 1)) * (1 + 2 * alpha)) := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  have step : m + 2 * (m * d + m * (d * d) + t * (1 + 2 * alpha)) ≤ m * (1 + 2 * (d + d * d + (2 * (k + 1)) * (1 + 2 * alpha))) := by
    rw [Nat.mul_add m 1, Nat.mul_one, show m * (2 * (d + d * d + (2 * (k + 1)) * (1 + 2 * alpha))) =
      2 * (m * (d + d * d + (2 * (k + 1)) * (1 + 2 * alpha))) by ac_rfl, Nat.mul_add m, Nat.mul_add m]; omega
  have hhi1 := Nat.mul_le_mul_left ((2 * (k + 1)) * (2 * (k + 1))) step
  have hhi2 := Nat.mul_lt_mul_of_pos_left hhost (by omega : 0 < m)
  have hmm : (m + 1) * m = m * m + m := Nat.add_one_mul m m
  rw [show ((2 * (k + 1)) * (2 * (k + 1))) * (m * (1 + 2 * (d + d * d + (2 * (k + 1)) * (1 + 2 * alpha)))) =
    m * (((2 * (k + 1)) * (2 * (k + 1))) * (1 + 2 * (d + d * d + (2 * (k + 1)) * (1 + 2 * alpha)))) by ac_rfl] at hhi1
  omega

def StarSuper (G : Nat → Nat → Prop) (u v : Nat) : Prop := G u v ∨ (u ≠ v ∧ (u = 0 ∨ v = 0))
theorem drop_cliqueFree3_star_diam2_collapse_knockout (G : Nat → Nat → Prop) :
    (∀ u v, u ≠ v → StarSuper G u v ∨ ∃ z, StarSuper G u z ∧ StarSuper G z v) ∧
    (∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b → G a b → ¬ CliqueFree3 (StarSuper G)) := by
  refine ⟨fun u v hne => ?_, fun a b ha hb _ hgab hcf => ?_⟩
  · by_cases hu : u = 0; · exact Or.inl (Or.inr ⟨hne, Or.inl hu⟩)
    by_cases hv : v = 0; · exact Or.inl (Or.inr ⟨hne, Or.inr hv⟩)
    exact Or.inr ⟨0, Or.inr ⟨hu, Or.inr rfl⟩, Or.inr ⟨Ne.symm hv, Or.inl rfl⟩⟩
  · exact hcf 0 a b (Or.inr ⟨Ne.symm ha, Or.inl rfl⟩) (Or.inl hgab) (Or.inr ⟨Ne.symm hb, Or.inl rfl⟩)
def BipHubK (r u v : Nat) : Prop :=
  (u < r ∧ r ≤ v ∧ v < 2 * r) ∨ (v < r ∧ r ≤ u ∧ u < 2 * r) ∨ (u = 2 * r ∧ v < r) ∨ (v = 2 * r ∧ u < r)
theorem bipartite_large_alpha_hub_collapse_knockout (r : Nat) :
    CliqueFree3 (BipHubK r) ∧ (∀ x y, x < r → y < r → BipHubK r x (2 * r) ∧ BipHubK r (2 * r) y) :=
  ⟨fun u v w h1 h2 h3 => by unfold BipHubK at h1 h2 h3; omega,
   fun _ _ hx hy => ⟨Or.inr (Or.inr (Or.inr ⟨rfl, hx⟩)), Or.inr (Or.inr (Or.inl ⟨rfl, hy⟩))⟩⟩
end Erdos619Core
