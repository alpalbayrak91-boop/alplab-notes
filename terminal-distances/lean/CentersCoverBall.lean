import CentersCoverBase
import PeakRounding

/-! The three-peak perimeter for any vertex cover. Only the integer
rounding lemma of the earlier development is used here. -/
namespace Centers.Cover
open SimpleGraph Finset Centers.Four

variable {V : Type*} {G : SimpleGraph V} {u v w : V} {C : Set V} {q : ℕ}

/-- The ordinary ceiling suffices except at radii one and two
when the center is outside the chosen cover. -/
noncomputable def score (C : Set V) (x : V) (r : ℕ) : ℕ := by
  classical
  exact if r = 1 ∧ x ∉ C then 0 else
        if r = 2 ∧ x ∉ C then 2 else (r+2)/3

theorem score_cap (C : Set V) (u : V) : AlpPeak.Cap (score C u) := by
  classical
  constructor
  · intro r hr
    unfold score
    split_ifs <;> omega
  by_cases hu : u ∈ C <;> simp [score,hu]

variable [Fintype V] [DecidableRel G.Adj]

theorem ball_witness (hc : G.IsVertexCover C) (conn : G.Connected)
    (pu : IsPeak G u) (hd : 2 ≤ G.dist u v) (r : ℕ) (hr : r ≤ G.dist u v) :
    ∃ T : Finset V, Pack G C T ∧ (∀ z ∈ T, G.dist u z < r) ∧ score C u r ≤ T.card := by
  classical
  by_cases hr0 : r = 0
  · subst r
    exact ⟨∅,⟨by simp,fun _ hx => False.elim (notMem_empty _ hx)⟩,by simp,by simp [score]⟩
  by_cases hr1 : r = 1
  · subst r
    by_cases hu : u ∈ C
    · have he := eligible_singleton (G:=G) hu
      exact ⟨{u},⟨he.2.1,he.2.2.1⟩,by simp,by simp [score,hu]⟩
    exact ⟨∅,⟨by simp,fun _ hx => False.elim (notMem_empty _ hx)⟩,by simp,by simp [score,hu]⟩
  by_cases hf : r = 2 ∧ u ∉ C
  · obtain ⟨rfl,hu⟩ := hf
    obtain ⟨a,b,ha,hb,hne,hn⟩ := peak_fork conn pu hd
    have hca := (hc ha).resolve_left hu
    have hcb := (hc hb).resolve_left hu
    have he := eligible_singleton (G:=G) hca
    have hA : Pack G C {a} := ⟨he.2.1,he.2.2.1⟩
    have hdist : 1 < G.dist a b := conn.one_lt_dist_of_ne_of_not_adj hne hn
    obtain ⟨hp,hs⟩ := hA.add_point hcb (by simpa using hdist)
    refine ⟨_,hp,?_,by rw [hs]; simp [score,hu]⟩
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl
    · rw [dist_eq_one_iff_adj.mpr hb]; decide
    rw [dist_eq_one_iff_adj.mpr ha]; decide
  obtain ⟨T,ht,hf',hb,hs⟩ := open_peak hc conn pu r (by omega) hr
  exact ⟨T,⟨ht,hf'⟩,hb,by simpa [score,hr1,hf] using hs⟩

/-- Perimeter bound with any capacity q of any cover. -/
theorem local_peak_perimeter (hc : G.IsVertexCover C) (conn : G.Connected)
    (cap : Capacity G C q) (pu : IsPeak G u) (pv : IsPeak G v) (pw : IsPeak G w)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) :
    G.dist u v + G.dist u w + G.dist v w + 3 ≤ 6*q := by
  classical
  obtain ⟨da,ha⟩ := peak_pair hc conn cap pu pv uv
  obtain ⟨db,hb⟩ := peak_pair hc conn cap pu pw uw
  obtain ⟨dc,hc'⟩ := peak_pair hc conn cap pv pw vw
  by_cases xa : 2 ≤ G.dist u v
  case neg => omega
  by_cases xb : 2 ≤ G.dist u w
  case neg => omega
  by_cases xc : 2 ≤ G.dist v w
  case neg => omega
  have positive (x : V) (hx : x ∈ C) : 0 < score C x 1 := by simp [score,hx]
  refine AlpPeak.perimeter da db dc
    (fun e => ⟨positive _ (ha xa e).1,positive _ (ha xa e).2⟩)
    (fun e => ⟨positive _ (hb xb e).1,positive _ (hb xb e).2⟩)
    (fun e => ⟨positive _ (hc' xc e).1,positive _ (hc' xc e).2⟩)
    (score_cap C u) (score_cap C v) (score_cap C w) ?_
  intro i j k hij hik hjk
  obtain ⟨A,hA,hAi,cA⟩ := ball_witness hc conn pu xa i (by omega)
  obtain ⟨B,hB,hBj,cB⟩ := ball_witness hc conn pv xc j (by omega)
  have xw : 2 ≤ G.dist w u := by rw [dist_comm]; exact xb
  obtain ⟨D,hD,hDk,cD⟩ := ball_witness hc conn pw xw k (by rw [dist_comm]; omega)
  obtain ⟨hAB,sAB⟩ := hA.join hB (fun x hx y hy => apart conn hij (hAi x hx) (hBj y hy))
  have cross (x : V) (hx : x ∈ A ∪ B) (y : V) (hy : y ∈ D) : 1 < G.dist x y := by
    rcases mem_union.mp hx with hx | hx
    · exact apart conn hik (hAi x hx) (hDk y hy)
    exact apart conn hjk (hBj x hx) (hDk y hy)
  obtain ⟨hAll,sAll⟩ := hAB.join hD cross
  have := cap _ hAll.1 hAll.2
  omega

#print axioms score_cap
#print axioms ball_witness
#print axioms local_peak_perimeter
end Centers.Cover
