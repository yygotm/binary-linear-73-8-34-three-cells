import BinaryBasics.Basic
import Binary58.Geometry
import CodeArithmetic.Weight
import Binary73.Types
import Binary73.Intrinsic
import Binary73.Parent51
import Binary73.Chart51
import Binary73.Position51
import Binary73.Gauss52
import Binary73.F4Refine79
import Binary73.F4Frame89
import Binary73.F4Bounds89
import Binary73.F4Rad89
import Binary73.F3Inner95
import Binary73.F2Joint103
import Binary73.F2Pair103

namespace Binary73.F1E5
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

/-- The index is a physical site. Equal labels at different sites count separately. -/
theorem shared_budget (sites : Finset (Fin 73)) (x y z : Fin 73 → Bool)
    (tx ty : ℤ)
    (hx : (∑ j ∈ sites, if x j = z j then (0:ℤ) else 1) ≤ tx)
    (hy : (∑ j ∈ sites, if y j = z j then (0:ℤ) else 1) ≤ ty) :
    (∑ j ∈ sites, if x j = y j then (0:ℤ) else 1) ≤ tx + ty := by
  refine le_trans ?_ (add_le_add hx hy)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  cases x j <;> cases y j <;> cases z j <;> decide

noncomputable section
variable {C : BinaryBasics.BinaryCode 73} {U : Submodule CodeArithmetic.F C}
    {ch : Binary73.Trunk51.Chart C U} {pos : Binary73.Trunk51.Position C U}
    {rs : Binary73.F4Refine79.Rows} {box : Binary73.F4T1.Box}

/-- Integer form on one physical frame. The site proof and the two demands
    use the same radical. The first word is any nonzero word of U. -/
theorem pair_sound (heavy : Binary73.Heavy71) (p : Binary73.Trunk51.Parent C U)
    (W : Binary73.F4T1.Frame pos ch rs) (ext : Binary73.F3T3.Exterior W)
    (hb : Binary73.F4T1.Holds box rs) (s : Fin 7)
    (hs : (Binary73.F4T1.shape s).image W.word = Binary73.Coincident52.rad C)
    (a b : Fin 16) (ha : a ≠ 0) :
    Binary73.F2E6.pairFails box a b
      (Binary73.F4T1.weightAt 0 (Binary73.F4T1.linesOf rs 0) a)
      (Binary73.F4T1.weightAt 2 (Binary73.F4T1.linesOf rs 2) b) s ≠ true := by
  have safe := Binary73.F2E6.no_pair_fail heavy p W ext hb s hs a b ha
  rw [W.readW,W.readW] at safe
  exact safe

end

#check Binary73.F1E5.shared_budget
#check Binary73.F1E5.pair_sound

#print axioms Binary73.F1E5.shared_budget
#print axioms Binary73.F1E5.pair_sound

end Binary73.F1E5
