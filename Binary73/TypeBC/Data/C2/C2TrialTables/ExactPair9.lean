import Binary73.TypeBC.Data.C2.C2TrialTables.ExactCore
import Binary73.TypeBC.Data.C2.D
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

open Binary73.TypeBC.Replay.Prepared.Exact
namespace ExactPair9
theorem v0 : pairValue d false 3 7 0x100000000000008010002040400 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff = 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa := by decide +kernel
def p0 : Op d := withPairValue d false 3 7 0x100000000000008010002040400 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa
  (by unfold pairAllowed; decide) (by decide) v0
theorem v1 : pairValue d false 3 7 0x800000004000000000000000000 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa = 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 := by decide +kernel
def p1 : Op d := withPairValue d false 3 7 0x800000004000000000000000000 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00
  (by unfold pairAllowed; decide) (by decide) v1
theorem v2 : pairValue d false 3 7 0x8000000040000000000104000000000000000000 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff = 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa := by decide +kernel
def p2 : Op d := withPairValue d false 3 7 0x8000000040000000000104000000000000000000 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa
  (by unfold pairAllowed; decide) (by decide) v2
theorem v3 : pairValue d false 3 7 0x80000020000000004800000000000000000000010000000000 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff = 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa := by decide +kernel
def p3 : Op d := withPairValue d false 3 7 0x80000020000000004800000000000000000000010000000000 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa
  (by unfold pairAllowed; decide) (by decide) v3
theorem v4 : pairValue d false 3 8 0x200000000000000 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff = 0xaa2200004400aa45feaa2200aa005511000022005522ff55110055 := by decide +kernel
def p4 : Op d := withPairValue d false 3 8 0x200000000000000 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff 0xaa2200004400aa45feaa2200aa005511000022005522ff55110055
  (by unfold pairAllowed; decide) (by decide) v4
theorem v5 : pairValue d false 3 8 0x1000000000000000000 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff = 0xaa2200004400aa45feaa2200aa005511000022005522ff55110055 := by decide +kernel
def p5 : Op d := withPairValue d false 3 8 0x1000000000000000000 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff 0xaa2200004400aa45feaa2200aa005511000022005522ff55110055
  (by unfold pairAllowed; decide) (by decide) v5
theorem v6 : pairValue d false 3 8 0x4000000000000000000 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff = 0xaa2200004400aa45feaa2200aa005511000022005522ff55110055 := by decide +kernel
def p6 : Op d := withPairValue d false 3 8 0x4000000000000000000 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff 0xaa2200004400aa45feaa2200aa005511000022005522ff55110055
  (by unfold pairAllowed; decide) (by decide) v6
theorem v7 : pairValue d false 3 8 0x800000000000000000000 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff = 0xaa2200004400aa45feaa2200aa005511000022005522ff55110055 := by decide +kernel
def p7 : Op d := withPairValue d false 3 8 0x800000000000000000000 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff 0xaa2200004400aa45feaa2200aa005511000022005522ff55110055
  (by unfold pairAllowed; decide) (by decide) v7
end ExactPair9
end Binary73.TypeBC.Data.C2
