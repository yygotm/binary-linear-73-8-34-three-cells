import Binary73.TypeBC.Data.C2.C2TrialTables.ExactCore
import Binary73.TypeBC.Data.C2.D
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

open Binary73.TypeBC.Replay.Prepared.Exact
namespace ExactPair32
theorem v0 : pairValue d false 4 6 0x80404020000000000000000000000000000000000 0x8000000000000001800000000000000000100000000000404000000800450010 = 0x8000000000000001800000000000000000100000000000000000000000040010 := by decide +kernel
def p0 : Op d := withPairValue d false 4 6 0x80404020000000000000000000000000000000000 0x8000000000000001800000000000000000100000000000404000000800450010 0x8000000000000001800000000000000000100000000000000000000000040010
  (by unfold pairAllowed; decide) (by decide) v0
theorem v1 : pairValue d false 4 6 0x80484020000000000000000200000000000000000 0x404000000800410000 = 0x0 := by decide +kernel
def p1 : Op d := withPairValue d false 4 6 0x80484020000000000000000200000000000000000 0x404000000800410000 0x0
  (by unfold pairAllowed; decide) (by decide) v1
theorem v2 : pairValue d false 4 6 0x2000000000000000000000000004010000000000008804000000 0x4000000000000000000000000010cc0000000080000004808080041000000108 = 0x10080000000080000000808080041000000100 := by decide +kernel
def p2 : Op d := withPairValue d false 4 6 0x2000000000000000000000000004010000000000008804000000 0x4000000000000000000000000010cc0000000080000004808080041000000108 0x10080000000080000000808080041000000100
  (by unfold pairAllowed; decide) (by decide) v2
theorem v3 : pairValue d false 4 7 0x1000000010001 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff = 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa := by decide +kernel
def p3 : Op d := withPairValue d false 4 7 0x1000000010001 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa
  (by unfold pairAllowed; decide) (by decide) v3
theorem v4 : pairValue d false 4 7 0x1000000020000000000000004 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff = 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa := by decide +kernel
def p4 : Op d := withPairValue d false 4 7 0x1000000020000000000000004 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa
  (by unfold pairAllowed; decide) (by decide) v4
theorem v5 : pairValue d false 4 8 0x1000000010001 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff = 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff := by decide +kernel
def p5 : Op d := withPairValue d false 4 8 0x1000000010001 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff
  (by unfold pairAllowed; decide) (by decide) v5
theorem v6 : pairValue d false 4 8 0x1000000020000000000000004 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff = 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff := by decide +kernel
def p6 : Op d := withPairValue d false 4 8 0x1000000020000000000000004 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff
  (by unfold pairAllowed; decide) (by decide) v6
theorem v7 : pairValue d false 4 9 0x1000000010001 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff = 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff := by decide +kernel
def p7 : Op d := withPairValue d false 4 9 0x1000000010001 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff
  (by unfold pairAllowed; decide) (by decide) v7
end ExactPair32
end Binary73.TypeBC.Data.C2
