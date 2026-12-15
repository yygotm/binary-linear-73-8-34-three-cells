import Binary73.TypeBC.Data.C2.C2TrialTables.ExactCore
import Binary73.TypeBC.Data.C2.D
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

open Binary73.TypeBC.Replay.Prepared.Exact
namespace ExactPair79
theorem v0 : pairValue d false 8 10 0x10000000000000900010000 0x40000000000000004000000000000000000 = 0x0 := by decide +kernel
def p0 : Op d := withPairValue d false 8 10 0x10000000000000900010000 0x40000000000000004000000000000000000 0x0
  (by unfold pairAllowed; decide) (by decide) v0
theorem v1 : pairValue d false 8 10 0x1000000000000000000000000 0xc00400800 = 0x400000800 := by decide +kernel
def p1 : Op d := withPairValue d false 8 10 0x1000000000000000000000000 0xc00400800 0x400000800
  (by unfold pairAllowed; decide) (by decide) v1
theorem v2 : pairValue d false 8 10 0x1000000000000000000000004 0x4221000000000000 = 0x221000000000000 := by decide +kernel
def p2 : Op d := withPairValue d false 8 10 0x1000000000000000000000004 0x4221000000000000 0x221000000000000
  (by unfold pairAllowed; decide) (by decide) v2
theorem v3 : pairValue d false 8 10 0x1000000000000000001000000 0x81000810000000 = 0x81000010000000 := by decide +kernel
def p3 : Op d := withPairValue d false 8 10 0x1000000000000000001000000 0x81000810000000 0x81000010000000
  (by unfold pairAllowed; decide) (by decide) v3
theorem v4 : pairValue d false 8 10 0x1000000000001000000000000 0x200c0800218000400 = 0x200c0800010000000 := by decide +kernel
def p4 : Op d := withPairValue d false 8 10 0x1000000000001000000000000 0x200c0800218000400 0x200c0800010000000
  (by unfold pairAllowed; decide) (by decide) v4
theorem v5 : pairValue d false 8 10 0x1000000000004020000000000 0x40000000000000004000000000000000000 = 0x0 := by decide +kernel
def p5 : Op d := withPairValue d false 8 10 0x1000000000004020000000000 0x40000000000000004000000000000000000 0x0
  (by unfold pairAllowed; decide) (by decide) v5
theorem v6 : pairValue d false 8 10 0x1000000020000000000000004 0x200000008800000000800000202080e114100000080a = 0x800000000800000002080e1041000000800 := by decide +kernel
def p6 : Op d := withPairValue d false 8 10 0x1000000020000000000000004 0x200000008800000000800000202080e114100000080a 0x800000000800000002080e1041000000800
  (by unfold pairAllowed; decide) (by decide) v6
theorem v7 : pairValue d false 8 10 0x1000000020000000000000004 0x200000008800040000802000202080e114700000080a = 0x800040000802000002080e1047000000800 := by decide +kernel
def p7 : Op d := withPairValue d false 8 10 0x1000000020000000000000004 0x200000008800040000802000202080e114700000080a 0x800040000802000002080e1047000000800
  (by unfold pairAllowed; decide) (by decide) v7
end ExactPair79
end Binary73.TypeBC.Data.C2
