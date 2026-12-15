import Binary73.TypeBC.Data.C2.C2TrialTables.ExactCore
import Binary73.TypeBC.Data.C2.D
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

open Binary73.TypeBC.Replay.Prepared.Exact
namespace ExactPair34
theorem v0 : pairValue d false 4 14 0x1000000010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff = 0xaa088aff44bf27e5f822000480502a22fc5fa7e0a0240aaea2ffa5f490148bf4 := by decide +kernel
def p0 : Op d := withPairValue d false 4 14 0x1000000010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0xaa088aff44bf27e5f822000480502a22fc5fa7e0a0240aaea2ffa5f490148bf4
  (by unfold pairAllowed; decide) (by decide) v0
theorem v1 : pairValue d false 4 14 0x1000000020000000000000004 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff = 0xaa088aff44bf27e5f822000480502a22fc5fa7e0a0240aaea2ffa5f490148bf4 := by decide +kernel
def p1 : Op d := withPairValue d false 4 14 0x1000000020000000000000004 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0xaa088aff44bf27e5f822000480502a22fc5fa7e0a0240aaea2ffa5f490148bf4
  (by unfold pairAllowed; decide) (by decide) v1
theorem v2 : pairValue d false 4 14 0x4010000000000000004000000 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff = 0xaa088aff44bf27e5f822000480502a22fc5fa7e0a0240aaea2ffa5f490148bf4 := by decide +kernel
def p2 : Op d := withPairValue d false 4 14 0x4010000000000000004000000 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0xaa088aff44bf27e5f822000480502a22fc5fa7e0a0240aaea2ffa5f490148bf4
  (by unfold pairAllowed; decide) (by decide) v2
theorem v3 : pairValue d false 4 14 0x2000000000000000000000001100000000 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff = 0xaa088aff44bf27e5f822000480502a22fc5fa7e0a0240aaea2ffa5f490148bf4 := by decide +kernel
def p3 : Op d := withPairValue d false 4 14 0x2000000000000000000000001100000000 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0xaa088aff44bf27e5f822000480502a22fc5fa7e0a0240aaea2ffa5f490148bf4
  (by unfold pairAllowed; decide) (by decide) v3
theorem v4 : pairValue d false 5 3 0x10000000000000000 0x301010000000000000200 = 0x100010000000000000000 := by decide +kernel
def p4 : Op d := withPairValue d false 5 3 0x10000000000000000 0x301010000000000000200 0x100010000000000000000
  (by unfold pairAllowed; decide) (by decide) v4
theorem v5 : pairValue d false 5 3 0x10000010000000000 0x100000000010000000000000000000000 = 0x10000000000000000000000 := by decide +kernel
def p5 : Op d := withPairValue d false 5 3 0x10000010000000000 0x100000000010000000000000000000000 0x10000000000000000000000
  (by unfold pairAllowed; decide) (by decide) v5
theorem v6 : pairValue d false 5 3 0x10000010000000000 0x10000000000000000010000000000000000004020000000404 = 0x4020000000404 := by decide +kernel
def p6 : Op d := withPairValue d false 5 3 0x10000010000000000 0x10000000000000000010000000000000000004020000000404 0x4020000000404
  (by unfold pairAllowed; decide) (by decide) v6
theorem v7 : pairValue d false 5 3 0x100000000000000000000 0x10000000000000000000000000200 = 0x10000000000000000000000000000 := by decide +kernel
def p7 : Op d := withPairValue d false 5 3 0x100000000000000000000 0x10000000000000000000000000200 0x10000000000000000000000000000
  (by unfold pairAllowed; decide) (by decide) v7
end ExactPair34
end Binary73.TypeBC.Data.C2
