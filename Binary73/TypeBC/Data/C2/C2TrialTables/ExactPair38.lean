import Binary73.TypeBC.Data.C2.C2TrialTables.ExactCore
import Binary73.TypeBC.Data.C2.D
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

open Binary73.TypeBC.Replay.Prepared.Exact
namespace ExactPair38
theorem v0 : pairValue d false 5 6 0x1000000000000000400000004 0x408010000000000004006c998001c00400000007000080808480149000001008 = 0x8000000000000000000000808080049000000000 := by decide +kernel
def p0 : Op d := withPairValue d false 5 6 0x1000000000000000400000004 0x408010000000000004006c998001c00400000007000080808480149000001008 0x8000000000000000000000808080049000000000
  (by unfold pairAllowed; decide) (by decide) v0
theorem v1 : pairValue d false 5 6 0x1000000000000000400000004 0x5000000000000000050129900111cc04000000a62000b6a080a014340000192a = 0x100800000000a0200002a080a0043400000920 := by decide +kernel
def p1 : Op d := withPairValue d false 5 6 0x1000000000000000400000004 0x5000000000000000050129900111cc04000000a62000b6a080a014340000192a 0x100800000000a0200002a080a0043400000920
  (by unfold pairAllowed; decide) (by decide) v1
theorem v2 : pairValue d false 5 8 0x2 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff = 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff := by decide +kernel
def p2 : Op d := withPairValue d false 5 8 0x2 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff
  (by unfold pairAllowed; decide) (by decide) v2
theorem v3 : pairValue d false 5 8 0x100 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff = 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff := by decide +kernel
def p3 : Op d := withPairValue d false 5 8 0x100 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff
  (by unfold pairAllowed; decide) (by decide) v3
theorem v4 : pairValue d false 5 8 0x400 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff = 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff := by decide +kernel
def p4 : Op d := withPairValue d false 5 8 0x400 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff
  (by unfold pairAllowed; decide) (by decide) v4
theorem v5 : pairValue d false 5 8 0x40000 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff = 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff := by decide +kernel
def p5 : Op d := withPairValue d false 5 8 0x40000 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff
  (by unfold pairAllowed; decide) (by decide) v5
theorem v6 : pairValue d false 5 8 0x2000000 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff = 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff := by decide +kernel
def p6 : Op d := withPairValue d false 5 8 0x2000000 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff
  (by unfold pairAllowed; decide) (by decide) v6
theorem v7 : pairValue d false 5 8 0x10000000000 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff = 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff := by decide +kernel
def p7 : Op d := withPairValue d false 5 8 0x10000000000 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff
  (by unfold pairAllowed; decide) (by decide) v7
end ExactPair38
end Binary73.TypeBC.Data.C2
