import Binary73.TypeBC.Data.C2.C2TrialTables.ExactCore
import Binary73.TypeBC.Data.C2.D
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

open Binary73.TypeBC.Replay.Prepared.Exact
namespace ExactPair51
theorem v0 : pairValue d false 5 9 0x10100000000000000000002000000 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff = 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff := by decide +kernel
def p0 : Op d := withPairValue d false 5 9 0x10100000000000000000002000000 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff
  (by unfold pairAllowed; decide) (by decide) v0
theorem v1 : pairValue d false 5 9 0x10100000100000000000002000002 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff = 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff := by decide +kernel
def p1 : Op d := withPairValue d false 5 9 0x10100000100000000000002000002 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff
  (by unfold pairAllowed; decide) (by decide) v1
theorem v2 : pairValue d false 5 9 0x2010000000100000000000000000000 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff = 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff := by decide +kernel
def p2 : Op d := withPairValue d false 5 9 0x2010000000100000000000000000000 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff
  (by unfold pairAllowed; decide) (by decide) v2
theorem v3 : pairValue d false 5 9 0x800000000000100000000010000000100 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff = 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff := by decide +kernel
def p3 : Op d := withPairValue d false 5 9 0x800000000000100000000010000000100 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff
  (by unfold pairAllowed; decide) (by decide) v3
theorem v4 : pairValue d false 5 9 0x40000000002010000000100000000000000000002 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff = 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff := by decide +kernel
def p4 : Op d := withPairValue d false 5 9 0x40000000002010000000100000000000000000002 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff
  (by unfold pairAllowed; decide) (by decide) v4
theorem v5 : pairValue d false 5 9 0x800000202000000000000000000008000102000000 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff = 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff := by decide +kernel
def p5 : Op d := withPairValue d false 5 9 0x800000202000000000000000000008000102000000 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff
  (by unfold pairAllowed; decide) (by decide) v5
theorem v6 : pairValue d false 5 9 0x2000008000002000000000008000100000400000100000000000400 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff = 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff := by decide +kernel
def p6 : Op d := withPairValue d false 5 9 0x2000008000002000000000008000100000400000100000000000400 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff
  (by unfold pairAllowed; decide) (by decide) v6
theorem v7 : pairValue d false 5 9 0x8000002000008000000000002000400000100000400000000000100 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff = 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff := by decide +kernel
def p7 : Op d := withPairValue d false 5 9 0x8000002000008000000000002000400000100000400000000000100 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff
  (by unfold pairAllowed; decide) (by decide) v7
end ExactPair51
end Binary73.TypeBC.Data.C2
