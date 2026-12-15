import Binary73.TypeBC.Data.C2.C2TrialTables.ExactCore
import Binary73.TypeBC.Data.C2.D
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

open Binary73.TypeBC.Replay.Prepared.Exact
namespace ExactPair0
theorem v0 : pairValue d false 1 6 0x1000000010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff = 0xf5f77500bb40dc1bafddfffbffbffddd03b05ebf7fdffffbdfa05ebf7fff7d7f := by decide +kernel
def p0 : Op d := withPairValue d false 1 6 0x1000000010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0xf5f77500bb40dc1bafddfffbffbffddd03b05ebf7fdffffbdfa05ebf7fff7d7f
  (by unfold pairAllowed; decide) (by decide) v0
theorem v1 : pairValue d false 1 6 0x4020001000000 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff = 0xf5f77500bb40dc1bafddfffbffbffddd03b05ebf7fdffffbdfa05ebf7fff7d7f := by decide +kernel
def p1 : Op d := withPairValue d false 1 6 0x4020001000000 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0xf5f77500bb40dc1bafddfffbffbffddd03b05ebf7fdffffbdfa05ebf7fff7d7f
  (by unfold pairAllowed; decide) (by decide) v1
theorem v2 : pairValue d false 1 6 0x1000000020000000000000004 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff = 0xf5f77500bb40dc1bafddfffbffbffddd03b05ebf7fdffffbdfa05ebf7fff7d7f := by decide +kernel
def p2 : Op d := withPairValue d false 1 6 0x1000000020000000000000004 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0xf5f77500bb40dc1bafddfffbffbffddd03b05ebf7fdffffbdfa05ebf7fff7d7f
  (by unfold pairAllowed; decide) (by decide) v2
theorem v3 : pairValue d false 1 6 0x4010000000000000004000000 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff = 0xf5f77500bb40dc1bafddfffbffbffddd03b05ebf7fdffffbdfa05ebf7fff7d7f := by decide +kernel
def p3 : Op d := withPairValue d false 1 6 0x4010000000000000004000000 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0xf5f77500bb40dc1bafddfffbffbffddd03b05ebf7fdffffbdfa05ebf7fff7d7f
  (by unfold pairAllowed; decide) (by decide) v3
theorem v4 : pairValue d false 1 6 0x2000000000000000000000001100000000 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff = 0xf5f77500bb40dc1bafddfffbffbffddd03b05ebf7fdffffbdfa05ebf7fff7d7f := by decide +kernel
def p4 : Op d := withPairValue d false 1 6 0x2000000000000000000000001100000000 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0xf5f77500bb40dc1bafddfffbffbffddd03b05ebf7fdffffbdfa05ebf7fff7d7f
  (by unfold pairAllowed; decide) (by decide) v4
theorem v5 : pairValue d false 1 6 0x2000000000000000000000000000000000000000008800000000 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff = 0xf5f77500bb40dc1bafddfffbffbffddd03b05ebf7fdffffbdfa05ebf7fff7d7f := by decide +kernel
def p5 : Op d := withPairValue d false 1 6 0x2000000000000000000000000000000000000000008800000000 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0xf5f77500bb40dc1bafddfffbffbffddd03b05ebf7fdffffbdfa05ebf7fff7d7f
  (by unfold pairAllowed; decide) (by decide) v5
theorem v6 : pairValue d false 2 4 0x200 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff = 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa := by decide +kernel
def p6 : Op d := withPairValue d false 2 4 0x200 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa
  (by unfold pairAllowed; decide) (by decide) v6
theorem v7 : pairValue d false 2 4 0x40000 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff = 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff := by decide +kernel
def p7 : Op d := withPairValue d false 2 4 0x40000 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff
  (by unfold pairAllowed; decide) (by decide) v7
end ExactPair0
end Binary73.TypeBC.Data.C2
