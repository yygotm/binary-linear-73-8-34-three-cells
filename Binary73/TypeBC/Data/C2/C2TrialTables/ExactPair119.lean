import Binary73.TypeBC.Data.C2.C2TrialTables.ExactCore
import Binary73.TypeBC.Data.C2.D
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

open Binary73.TypeBC.Replay.Prepared.Exact
namespace ExactPair119
theorem v0 : pairValue d false 11 13 0x1000100000001 0x5000000000000000000000000000c800000000a0000032a080a004140000082a = 0x800000000a0000002a080a0041400000820 := by decide +kernel
def p0 : Op d := withPairValue d false 11 13 0x1000100000001 0x5000000000000000000000000000c800000000a0000032a080a004140000082a 0x800000000a0000002a080a0041400000820
  (by unfold pairAllowed; decide) (by decide) v0
theorem v1 : pairValue d false 11 13 0x1000100010001 0x880000000080000000008080041000000008 = 0x80000000080000000008080041000000000 := by decide +kernel
def p1 : Op d := withPairValue d false 11 13 0x1000100010001 0x880000000080000000008080041000000008 0x80000000080000000008080041000000000
  (by unfold pairAllowed; decide) (by decide) v1
theorem v2 : pairValue d false 11 13 0x1000100010001 0x2000000000000000080000a82000410100a0000 = 0xa8200041010000000 := by decide +kernel
def p2 : Op d := withPairValue d false 11 13 0x1000100010001 0x2000000000000000080000a82000410100a0000 0xa8200041010000000
  (by unfold pairAllowed; decide) (by decide) v2
theorem v3 : pairValue d false 11 13 0x1000100010001 0x4000000000000000000000000000400000000080000000800080041000000008 = 0x80000000800080041000000000 := by decide +kernel
def p3 : Op d := withPairValue d false 11 13 0x1000100010001 0x4000000000000000000000000000400000000080000000800080041000000008 0x80000000800080041000000000
  (by unfold pairAllowed; decide) (by decide) v3
theorem v4 : pairValue d false 11 13 0x1000400000000 0x8000020 = 0x20 := by decide +kernel
def p4 : Op d := withPairValue d false 11 13 0x1000400000000 0x8000020 0x20
  (by unfold pairAllowed; decide) (by decide) v4
theorem v5 : pairValue d false 11 13 0x1020000000000 0xc00210420 = 0x400000020 := by decide +kernel
def p5 : Op d := withPairValue d false 11 13 0x1020000000000 0xc00210420 0x400000020
  (by unfold pairAllowed; decide) (by decide) v5
theorem v6 : pairValue d false 11 13 0x1020000000000 0x90000000010400000 = 0x80000000010000000 := by decide +kernel
def p6 : Op d := withPairValue d false 11 13 0x1020000000000 0x90000000010400000 0x80000000010000000
  (by unfold pairAllowed; decide) (by decide) v6
theorem v7 : pairValue d false 11 13 0x4000000000004 0x21000000000 = 0x1000000000 := by decide +kernel
def p7 : Op d := withPairValue d false 11 13 0x4000000000004 0x21000000000 0x1000000000
  (by unfold pairAllowed; decide) (by decide) v7
end ExactPair119
end Binary73.TypeBC.Data.C2
