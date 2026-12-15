import BinaryBasics.Basic
import Binary58.Geometry
import CodeArithmetic.Weight
import Binary73.Types
import Binary73.Parent51
import Binary73.Position51
import Binary73.Chart51
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F3Refine93
import Binary73.F3Frame94
import Binary73.F3Inner95
import Binary73.F3Cut96
import Binary73.F4Frame89
import Binary73.F4Bounds89
import Binary73.F4Rad89

namespace Binary73.E7T1
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

/-- In a given key the same e offset works for all seven radical shapes. -/
def One (q : Binary73.F2E2.Key) (i : Fin 16) : Prop :=
  ∀ s : Fin 7, Binary73.F3T2.fails (Binary73.F2E2.boxFor q) (2,i)
    (Binary73.F4T1.weightAt 2 q.2.1.2.2 i) s = true

open scoped Classical
noncomputable section
variable {C : BinaryBasics.BinaryCode 73} {U : Submodule CodeArithmetic.F C}
    {ch : Binary73.Trunk51.Chart C U} {pos : Binary73.Trunk51.Position C U}

theorem reject_frame (heavy : Binary73.Heavy71) (p : Binary73.Trunk51.Parent C U)
    {x : Binary73.F3Refine93.Rows} {a b c : Fin 256}
    (W : Binary73.F4T1.Frame pos ch (Binary73.F3T4.rewrap x))
    (ext : Binary73.F3T3.Exterior W)
    (hb : Binary73.F4T1.Holds (Binary73.F2E2.boxFor (Binary73.F2E2.readKey a b c x))
      (Binary73.F3T4.rewrap x))
    (cert : ∃ i, Binary73.E7T1.One (Binary73.F2E2.readKey a b c x) i) : False := by
  obtain ⟨i,allShapes⟩ := cert
  obtain ⟨s,hs⟩ := Binary73.F4T1.one_shape p W
  have safe := Binary73.F3T2.no_fail heavy p W ext hb s hs (2,i)
    (show (2 : Fin 8) ≠ 0 by decide)
  rw [W.readW] at safe
  exact safe (allShapes s)

end

#check Binary73.E7T1.One
#check Binary73.E7T1.reject_frame

#print axioms Binary73.E7T1.One
#print axioms Binary73.E7T1.reject_frame

end Binary73.E7T1
