import Binary73.TypeBC.Data.C2.C2TrialTables.ExactCore
import Binary73.TypeBC.Data.C2.D
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

open Binary73.TypeBC.Replay.Prepared.Exact
namespace ExactPair120
theorem v0 : pairValue d false 11 13 0x4000000000004 0x80000800000000 = 0x80000000000000 := by decide +kernel
def p0 : Op d := withPairValue d false 11 13 0x4000000000004 0x80000800000000 0x80000000000000
  (by unfold pairAllowed; decide) (by decide) v0
theorem v1 : pairValue d false 11 13 0x4020201000000 0x4000000000000000000000000000400000000000000000808080001000000000 = 0x808080001000000000 := by decide +kernel
def p1 : Op d := withPairValue d false 11 13 0x4020201000000 0x4000000000000000000000000000400000000000000000808080001000000000 0x808080001000000000
  (by unfold pairAllowed; decide) (by decide) v1
theorem v2 : pairValue d false 11 13 0x20000020000000000 0x28000001000400000 = 0x28000001000000000 := by decide +kernel
def p2 : Op d := withPairValue d false 11 13 0x20000020000000000 0x28000001000400000 0x28000001000000000
  (by unfold pairAllowed; decide) (by decide) v2
theorem v3 : pairValue d false 11 13 0x20000020000000000 0x800000000000010000 = 0x800000000000000000 := by decide +kernel
def p3 : Op d := withPairValue d false 11 13 0x20000020000000000 0x800000000000010000 0x800000000000000000
  (by unfold pairAllowed; decide) (by decide) v3
theorem v4 : pairValue d false 11 13 0x20000020000000000 0x804000040810010000 = 0x800000040010000000 := by decide +kernel
def p4 : Op d := withPairValue d false 11 13 0x20000020000000000 0x804000040810010000 0x800000040010000000
  (by unfold pairAllowed; decide) (by decide) v4
theorem v5 : pairValue d false 11 13 0x10000000000000000010000 0x204200000800010800 = 0x200200000000000800 := by decide +kernel
def p5 : Op d := withPairValue d false 11 13 0x10000000000000000010000 0x204200000800010800 0x200200000000000800
  (by unfold pairAllowed; decide) (by decide) v5
theorem v6 : pairValue d false 11 13 0x1000000000000000000000000 0x4000000000000000 = 0x0 := by decide +kernel
def p6 : Op d := withPairValue d false 11 13 0x1000000000000000000000000 0x4000000000000000 0x0
  (by unfold pairAllowed; decide) (by decide) v6
theorem v7 : pairValue d false 11 13 0x1000000000000000000000004 0x1 = 0x0 := by decide +kernel
def p7 : Op d := withPairValue d false 11 13 0x1000000000000000000000004 0x1 0x0
  (by unfold pairAllowed; decide) (by decide) v7
end ExactPair120
end Binary73.TypeBC.Data.C2
