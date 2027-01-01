import CentersFive
import PeakBall

/-! The quantitative improvement on five or more local degree maxima.
The perimeter theorem comes from the earlier PeakBall module. -/
namespace Centers

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem perimeter_of_peaks (hconn : G.Connected) {S : Finset V}
    (hp : ∀ x ∈ S, IsPeak G x) :
    Perimeter G S (bipartiteOrder G - G.indepNum) := by
  intro x hx y hy z hz hxy hxz hyz
  exact SimpleGraph.local_peak_perimeter G hconn (hp x hx) (hp y hy) (hp z hz) hxy hxz hyz

/-- For any finite connected graph with bipartite gap g ≥ 2, the
mean distance on at least five peaks is at most 2g−1−2(g−1)/25. -/
theorem five_or_more_peaks (hconn : G.Connected) (S : Finset V)
    (hs : 5 ≤ S.card) (hp : ∀ x ∈ S, ∀ y, G.Adj x y → G.degree y ≤ G.degree x)
    (hg : 2 ≤ bipartiteOrder G - G.indepNum) :
    let g : ℕ := bipartiteOrder G - G.indepNum
    Terminals.terminalAverage G S ≤ 2*(g:ℝ)-1 - 2*((g:ℝ)-1)/25 := by
  obtain ⟨C,hc,hmin⟩ := exists_min_cover G
  exact improved_peak_average hg hc hconn
    (fun _ hsub hind => (card_le_induced hsub hind).trans
      (hmin.le.trans (coverMin_le_gap G))) S hs hp (perimeter_of_peaks hconn hp)

#print axioms perimeter_of_peaks
#print axioms five_or_more_peaks
end Centers
