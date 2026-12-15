import Binary73.TypeBC.Data.C2.C2TrialTables.ExactCore
import Binary73.TypeBC.Data.C2.D
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

open Binary73.TypeBC.Replay.Prepared.Exact
namespace ExactPair118
theorem v0 : pairValue d false 11 13 0x4000000 0x400210020 = 0x400000020 := by decide +kernel
def p0 : Op d := withPairValue d false 11 13 0x4000000 0x400210020 0x400000020
  (by unfold pairAllowed; decide) (by decide) v0
theorem v1 : pairValue d false 11 13 0x100010000 0x4000000800010800 = 0x800 := by decide +kernel
def p1 : Op d := withPairValue d false 11 13 0x100010000 0x4000000800010800 0x800
  (by unfold pairAllowed; decide) (by decide) v1
theorem v2 : pairValue d false 11 13 0x100010000 0x200000000000010000 = 0x200000000000000000 := by decide +kernel
def p2 : Op d := withPairValue d false 11 13 0x100010000 0x200000000000010000 0x200000000000000000
  (by unfold pairAllowed; decide) (by decide) v2
theorem v3 : pairValue d false 11 13 0x20000000000 0x10000000210000001 = 0x10000000 := by decide +kernel
def p3 : Op d := withPairValue d false 11 13 0x20000000000 0x10000000210000001 0x10000000
  (by unfold pairAllowed; decide) (by decide) v3
theorem v4 : pairValue d false 11 13 0x1000000000000 0x10000000000000001 = 0x0 := by decide +kernel
def p4 : Op d := withPairValue d false 11 13 0x1000000000000 0x10000000000000001 0x0
  (by unfold pairAllowed; decide) (by decide) v4
theorem v5 : pairValue d false 11 13 0x1000000000001 0x200000000000000001 = 0x200000000000000000 := by decide +kernel
def p5 : Op d := withPairValue d false 11 13 0x1000000000001 0x200000000000000001 0x200000000000000000
  (by unfold pairAllowed; decide) (by decide) v5
theorem v6 : pairValue d false 11 13 0x1000000010001 0x5000000000000000000000000000400000000000000010a00020041000000020 = 0xa00020041000000020 := by decide +kernel
def p6 : Op d := withPairValue d false 11 13 0x1000000010001 0x5000000000000000000000000000400000000000000010a00020041000000020 0xa00020041000000020
  (by unfold pairAllowed; decide) (by decide) v6
theorem v7 : pairValue d false 11 13 0x1000100000001 0x4000000000000000000000000000c80000000080000000808080041000000008 = 0x80000000080000000808080041000000000 := by decide +kernel
def p7 : Op d := withPairValue d false 11 13 0x1000100000001 0x4000000000000000000000000000c80000000080000000808080041000000008 0x80000000080000000808080041000000000
  (by unfold pairAllowed; decide) (by decide) v7
end ExactPair118
end Binary73.TypeBC.Data.C2
