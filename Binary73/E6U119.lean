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
import Binary73.E6Pair119

namespace Binary73.E6T2
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

def uFails (box : Binary73.F4T1.Box) (u : Binary73.Trunk51.Label) (wx : ℤ) (s : Fin 7) : Bool :=
  decide (1168 - 8 * Binary73.F3T2.radLow box s + 2 * Binary73.F4T1.bonus (0,u) s + (-32) * 4 + 2 * Binary73.F3T2.upper box true (0,u) <
    2 * Binary73.F4T1.demand box (0,u) wx + 2 * Binary73.F3T2.lower box true (0,0) + Binary73.F3T2.lower box false (0,u))

open scoped BigOperators Classical
noncomputable section
variable {C : BinaryBasics.BinaryCode 73} {U : Submodule CodeArithmetic.F C}
  {ch : Binary73.Trunk51.Chart C U} {pos : Binary73.Trunk51.Position C U}
  {rs : Binary73.F4Refine79.Rows} {box : Binary73.F4T1.Box}

theorem no_u_fail (heavy : Binary73.Heavy71) (p : Binary73.Trunk51.Parent C U) (W : Binary73.F4T1.Frame pos ch rs)
    (ext : Binary73.F3T3.Exterior W) (hb : Binary73.F4T1.Holds box rs) (s : Fin 7)
    (hs : (Binary73.F4T1.shape s).image W.word = Binary73.Coincident52.rad C) (u : Binary73.Trunk51.Label) (hu : u ≠ 0) :
    uFails box u (Binary58.wt (W.word (0,u)).val) s ≠ true := by
  have need := Binary73.F2E6.demand_nonzero heavy p W hb s hs (0,u) (fun h => hu (congrArg Prod.snd h))
  have tauMax := tau_U p W ext s hs u
  have rk : Binary73.F3T2.radLow box s ≤ 2 * (73 - (Binary73.Coincident52.nZero C:ℤ)) := by
    rw [← Binary73.Coincident52.rad_weight_sum p,← hs,Finset.sum_image W.inj.injOn]
    exact Finset.sum_le_sum (fun i _ => Binary73.F4T1.lowW_le W hb i)
  have a := (Binary73.F3T2.moment_bounds W hb true (0,0)).1
  have b := (Binary73.F3T2.moment_bounds W hb true (0,u)).2
  have d := (Binary73.F3T2.moment_bounds W hb false (0,u)).1
  intro h
  unfold uFails at h
  have bad := of_decide_eq_true h
  omega

end

#check Binary73.E6T2.uFails
#check Binary73.E6T2.no_u_fail

#print axioms Binary73.E6T2.uFails
#print axioms Binary73.E6T2.no_u_fail

end Binary73.E6T2
