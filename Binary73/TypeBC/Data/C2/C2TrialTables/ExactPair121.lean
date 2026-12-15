import Binary73.TypeBC.Data.C2.C2TrialTables.ExactCore
import Binary73.TypeBC.Data.C2.D
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

open Binary73.TypeBC.Replay.Prepared.Exact
namespace ExactPair121
theorem v0 : pairValue d false 11 13 0x1000000000000000000000004 0x200000000400000 = 0x200000000000000 := by decide +kernel
def p0 : Op d := withPairValue d false 11 13 0x1000000000000000000000004 0x200000000400000 0x200000000000000
  (by unfold pairAllowed; decide) (by decide) v0
theorem v1 : pairValue d false 11 13 0x1000000000000000000000004 0x4000000800000000 = 0x0 := by decide +kernel
def p1 : Op d := withPairValue d false 11 13 0x1000000000000000000000004 0x4000000800000000 0x0
  (by unfold pairAllowed; decide) (by decide) v1
theorem v2 : pairValue d false 11 13 0x1000000000000000100000000 0x600000001 = 0x400000000 := by decide +kernel
def p2 : Op d := withPairValue d false 11 13 0x1000000000000000100000000 0x600000001 0x400000000
  (by unfold pairAllowed; decide) (by decide) v2
theorem v3 : pairValue d false 11 13 0x1000000000000000100000000 0x800000800 = 0x800 := by decide +kernel
def p3 : Op d := withPairValue d false 11 13 0x1000000000000000100000000 0x800000800 0x800
  (by unfold pairAllowed; decide) (by decide) v3
theorem v4 : pairValue d false 11 13 0x1000000000000000100000000 0x80000800000000 = 0x80000000000000 := by decide +kernel
def p4 : Op d := withPairValue d false 11 13 0x1000000000000000100000000 0x80000800000000 0x80000000000000
  (by unfold pairAllowed; decide) (by decide) v4
theorem v5 : pairValue d false 11 13 0x1000000000000000100000000 0x120000000008000000 = 0x20000000000000000 := by decide +kernel
def p5 : Op d := withPairValue d false 11 13 0x1000000000000000100000000 0x120000000008000000 0x20000000000000000
  (by unfold pairAllowed; decide) (by decide) v5
theorem v6 : pairValue d false 11 13 0x1000000000000000400000004 0x80000000000000000000000000028220220000000000802 = 0x80000000000000000000000000008220220000000000800 := by decide +kernel
def p6 : Op d := withPairValue d false 11 13 0x1000000000000000400000004 0x80000000000000000000000000028220220000000000802 0x80000000000000000000000000008220220000000000800
  (by unfold pairAllowed; decide) (by decide) v6
theorem v7 : pairValue d false 11 13 0x1000000000000000400000004 0x1000000000000000000000000000000000000020000010200020000000000822 = 0x20000000200020000000000820 := by decide +kernel
def p7 : Op d := withPairValue d false 11 13 0x1000000000000000400000004 0x1000000000000000000000000000000000000020000010200020000000000822 0x20000000200020000000000820
  (by unfold pairAllowed; decide) (by decide) v7
end ExactPair121
end Binary73.TypeBC.Data.C2
