import BinaryBasics.Basic
import Binary58.Geometry
import CodeArithmetic.Weight
import CodeArithmetic.Walsh
import Binary73.Types
import Binary73.Parent51
import Binary73.Chart51
import Binary73.Position51
import Binary73.Gauss52
import Binary73.Exclusion52
import Binary73.Global62056
import Binary73.OuterJ57
import Binary73.OuterMixed57
import Binary73.F4Refine79
import Binary73.F4Frame89
import Binary73.F4Bounds89
import Binary73.F4Rad89
import Binary73.F3Inner95
import Binary73.F3Moments96
import Binary73.F3Signs96
import Binary73.F3Tau96
import Binary73.F3Cut96
import Binary73.F2Pair103
import Binary73.E8Joint121

namespace Binary73.E8T0
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

def eeFails (box : Binary73.F4T1.Box) (a b : Binary73.Trunk51.Label) (wa wb : ℤ) (s : Fin 7) : Bool :=
  decide (2592 - 8 * Binary73.F4T1.radCost box (2,a) (2,b) s -
    2 * Binary73.F3T2.lower box true (0,0) - 2 * Binary73.F3T2.lower box true (Binary73.F4T1.plus (2,a) (2,b)) +
    2 * Binary73.F3T2.upper box true (2,a) + 2 * Binary73.F3T2.upper box true (2,b) -
    Binary73.F3T2.lower box false (2,a) - Binary73.F3T2.lower box false (2,b) +
    2 * (Binary73.F4T1.bonus (2,a) s + Binary73.F4T1.bonus (2,b) s) <
    2 * (Binary73.F4T1.demand box (2,a) wa + Binary73.F4T1.demand box (2,b) wb))

open scoped BigOperators Classical
noncomputable section
variable {C : BinaryBasics.BinaryCode 73} {U : Submodule CodeArithmetic.F C}
  {ch : Binary73.Trunk51.Chart C U} {pos : Binary73.Trunk51.Position C U}
  {rs : Binary73.F4Refine79.Rows} {box : Binary73.F4T1.Box}

theorem no_ee_fail (heavy : Binary73.Heavy71) (p : Binary73.Trunk51.Parent C U) (W : Binary73.F4T1.Frame pos ch rs)
    (ext : Binary73.F3T3.Exterior W) (hb : Binary73.F4T1.Holds box rs)
    (s : Fin 7) (hs : (Binary73.F4T1.shape s).image W.word = Binary73.Coincident52.rad C) (a b : Binary73.Trunk51.Label) :
    eeFails box a b (Binary58.wt (W.word (2,a)).val) (Binary58.wt (W.word (2,b)).val) s ≠ true := by
  have dx := Binary73.F4T1.demand_le heavy p W hb s hs (2,a) (show (2 : Fin 8) ≠ 0 by decide)
  have dy := Binary73.F4T1.demand_le heavy p W hb s hs (2,b) (show (2 : Fin 8) ≠ 0 by decide)
  have cost := Binary73.F4T1.cost_le W hb s hs (2,a) (2,b)
  have joint := Binary73.E8T0.tau_ee p W ext s hs a b
  simp only [W.add] at joint
  have o := (Binary73.F3T2.moment_bounds W hb true (0,0)).1
  have z := (Binary73.F3T2.moment_bounds W hb true (Binary73.F4T1.plus (2,a) (2,b))).1
  have x := (Binary73.F3T2.moment_bounds W hb true (2,a)).2
  have y := (Binary73.F3T2.moment_bounds W hb true (2,b)).2
  have lx := (Binary73.F3T2.moment_bounds W hb false (2,a)).1
  have ly := (Binary73.F3T2.moment_bounds W hb false (2,b)).1
  intro test
  unfold eeFails at test
  have bad := of_decide_eq_true test
  omega

end

#check Binary73.E8T0.eeFails
#check Binary73.E8T0.no_ee_fail

#print axioms Binary73.E8T0.eeFails
#print axioms Binary73.E8T0.no_ee_fail

end Binary73.E8T0
