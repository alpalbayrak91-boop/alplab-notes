import CentersFourFinal
import CentersTransfer

namespace Centers
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Equality in the mean distance for any four distinct local degree maxima. -/
theorem four_peak_mean {g : ℕ} (heq : g = bipartiteOrder G - G.indepNum)
    (hg : 2 ≤ g) (conn : G.Connected) {u v w z : V}
    (pu : IsPeak G u) (pv : IsPeak G v) (pw : IsPeak G w) (pz : IsPeak G z)
    (uv : u ≠ v) (uw : u ≠ w) (uz : u ≠ z) (vw : v ≠ w) (vz : v ≠ z) (wz : w ≠ z) :
    Terminals.terminalAverage G {u,v,w,z} = 2*(g:ℝ)-1 ↔
    G.dist w z = G.dist u v ∧ G.dist v z = G.dist u w ∧ G.dist v w = G.dist u z ∧
    ((G.dist u v = 1 ∧ G.dist u w = 3*g-2 ∧ G.dist u z = 3*g-2) ∨
     (G.dist u w = 1 ∧ G.dist u v = 3*g-2 ∧ G.dist u z = 3*g-2) ∨
     (G.dist u z = 1 ∧ G.dist u v = 3*g-2 ∧ G.dist u w = 3*g-2)) := by
  rw [← four_peak_equality heq hg conn pu pv pw pz uv uw uz vw vz wz]
  let D := G.dist u v + G.dist u w + G.dist u z + G.dist v w + G.dist v z + G.dist w z
  have he : Terminals.terminalAverage G {u,v,w,z} = (D:ℝ)/6 := by
    unfold Terminals.terminalAverage D
    simp [uv,uw,uz,vw,vz,wz]
    rw [G.dist_comm (u:=v) (v:=u),G.dist_comm (u:=w) (v:=u),G.dist_comm (u:=w) (v:=v),
      G.dist_comm (u:=z) (v:=u),G.dist_comm (u:=z) (v:=v),G.dist_comm (u:=z) (v:=w)]
    ring
  rw [he, div_eq_iff (by norm_num : (6:ℝ) ≠ 0)]
  have he' : (2*(g:ℝ)-1)*6 = ((6*(2*g-1):ℕ):ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_mul]
    norm_num
    ring
  rw [he', Nat.cast_inj]

#print axioms four_peak_mean
end Centers
