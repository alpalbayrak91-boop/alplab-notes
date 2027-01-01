import CentersFourClass
import PeakBall

/-! Equality for four distinct local degree maxima. The sum of the six
unordered distances is six times the terminal mean. -/
namespace Centers
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
set_option maxHeartbeats 1500000 in
theorem four_peak_equality {g : ℕ} (heq : g = bipartiteOrder G - G.indepNum)
    (hg : 2 ≤ g) (conn : G.Connected) {u v w z : V}
    (pu : IsPeak G u) (pv : IsPeak G v) (pw : IsPeak G w) (pz : IsPeak G z)
    (uv : u ≠ v) (uw : u ≠ w) (uz : u ≠ z) (vw : v ≠ w) (vz : v ≠ z) (wz : w ≠ z) :
    G.dist u v + G.dist u w + G.dist u z + G.dist v w + G.dist v z + G.dist w z =
      6*(2*g-1) ↔
    G.dist w z = G.dist u v ∧ G.dist v z = G.dist u w ∧ G.dist v w = G.dist u z ∧
    ((G.dist u v = 1 ∧ G.dist u w = 3*g-2 ∧ G.dist u z = 3*g-2) ∨
     (G.dist u w = 1 ∧ G.dist u v = 3*g-2 ∧ G.dist u z = 3*g-2) ∨
     (G.dist u z = 1 ∧ G.dist u v = 3*g-2 ∧ G.dist u w = 3*g-2)) := by
  constructor
  case mpr => intro h; omega
  intro hsum
  have he : G.largestInducedBipartiteSubgraphSize - G.indepNum = g := heq.symm
  have t1 := local_peak_perimeter G conn pu pv pw uv uw vw
  have t2 := local_peak_perimeter G conn pu pv pz uv uz vz
  have t3 := local_peak_perimeter G conn pu pw pz uw uz wz
  have t4 := local_peak_perimeter G conn pv pw pz vw vz wz
  rw [he] at t1 t2 t3 t4
  have e1 : G.dist w z = G.dist u v := by omega
  have e2 : G.dist v z = G.dist u w := by omega
  have e3 : G.dist v w = G.dist u z := by omega
  refine ⟨e1,e2,e3,?_⟩
  have e1' : G.dist z w = G.dist u v := by rw [dist_comm]; exact e1
  have e2' : G.dist z v = G.dist u w := by rw [dist_comm]; exact e2
  have e3' : G.dist w v = G.dist u z := by rw [dist_comm]; exact e3
  obtain ⟨C,hc,hmin⟩ := exists_min_cover G
  have cap : Four.Capacity G C g := by
    intro T ht hf
    exact (card_le_induced ht hf).trans (hmin.le.trans ((coverMin_le_gap G).trans heq.ge))
  have solve (x y t : V) (px : IsPeak G x) (py : IsPeak G y) (pt : IsPeak G t)
      (ux : u ≠ x) (uy : u ≠ y)
      (h0 : G.dist y t = G.dist u x) (h1 : G.dist t x = G.dist u y) (h2 : G.dist y x = G.dist u t)
      (h3 : G.dist u y ≤ G.dist u t ∧ G.dist u t ≤ G.dist u x)
      (h4 : G.dist u y + G.dist u t + G.dist u x + 3 = 6*g) :
      G.dist u y = 1 ∧ G.dist u t = 3*g-2 ∧ G.dist u x = 3*g-2 := by
    have d := dist_add_two_local_peaks G conn pu px ux
    rw [he] at d
    exact Four.classify_sorted conn hc cap hg pu px py pt rfl h0 rfl h1 rfl h2
      (conn.pos_dist_of_ne uy) h3.1 h3.2 h4 d
  have ord :
      (G.dist u w ≤ G.dist u z ∧ G.dist u z ≤ G.dist u v) ∨
      (G.dist u z ≤ G.dist u w ∧ G.dist u w ≤ G.dist u v) ∨
      (G.dist u v ≤ G.dist u z ∧ G.dist u z ≤ G.dist u w) ∨
      (G.dist u z ≤ G.dist u v ∧ G.dist u v ≤ G.dist u w) ∨
      (G.dist u v ≤ G.dist u w ∧ G.dist u w ≤ G.dist u z) ∨
      (G.dist u w ≤ G.dist u v ∧ G.dist u v ≤ G.dist u z) := by omega
  rcases ord with o | o | o | o | o | o
  · have hh := solve v w z pv pw pz uv uw e1 e2' e3' o (by omega)
    exact .inr (.inl ⟨hh.1,hh.2.2,hh.2.1⟩)
  · have hh := solve v z w pv pz pw uv uz e1' e3' e2' o (by omega)
    exact .inr (.inr ⟨hh.1,hh.2.2,hh.2.1⟩)
  · have hh := solve w v z pw pv pz uw uv e2 e1' e3 o (by omega)
    exact .inl ⟨hh.1,hh.2.2,hh.2.1⟩
  · exact .inr (.inr (solve w z v pw pz pv uw uz e2' e3 e1' o (by omega)))
  · exact .inl (solve z v w pz pv pw uz uv e3 e1 e2 o (by omega))
  · exact .inr (.inl (solve z w v pz pw pv uz uw e3' e2 e1 o (by omega)))

#print axioms four_peak_equality
end Centers
