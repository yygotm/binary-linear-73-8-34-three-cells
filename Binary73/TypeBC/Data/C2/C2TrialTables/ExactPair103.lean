import Binary73.TypeBC.Data.C2.C2TrialTables.ExactCore
import Binary73.TypeBC.Data.C2.D
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

open Binary73.TypeBC.Replay.Prepared.Exact
namespace ExactPair103
theorem v0 : pairValue d false 10 11 0x10000000200080003 0x244200d22200252c00224332d32d2211009911002266001111999966 = 0x244000d22200250400004110d3052200009911002222000000889922 := by decide +kernel
def p0 : Op d := withPairValue d false 10 11 0x10000000200080003 0x244200d22200252c00224332d32d2211009911002266001111999966 0x244000d22200250400004110d3052200009911002222000000889922
  (by unfold pairAllowed; decide) (by decide) v0
theorem v1 : pairValue d false 10 11 0x10000000200080003 0x4442015400a2454aa20043cd554a0301000f07030305030001070f05 = 0x4440015400a24540a20041cd55400300000f07010300010000060f00 := by decide +kernel
def p1 : Op d := withPairValue d false 10 11 0x10000000200080003 0x4442015400a2454aa20043cd554a0301000f07030305030001070f05 0x4440015400a24540a20041cd55400300000f07010300010000060f00
  (by unfold pairAllowed; decide) (by decide) v1
theorem v2 : pairValue d false 10 11 0x10000000200080003 0x19999fe6733339867333399fe6666ccccff339999cc339999ccff3333 = 0x19911dc6733339845320111dc6644cc88ee339999cc22990088ee3322 := by decide +kernel
def p2 : Op d := withPairValue d false 10 11 0x10000000200080003 0x19999fe6733339867333399fe6666ccccff339999cc339999ccff3333 0x19911dc6733339845320111dc6644cc88ee339999cc22990088ee3322
  (by unfold pairAllowed; decide) (by decide) v2
theorem v3 : pairValue d false 10 11 0x10100000000000001 0x10000000000000a020102010500 = 0x10000000000000a000002000500 := by decide +kernel
def p3 : Op d := withPairValue d false 10 11 0x10100000000000001 0x10000000000000a020102010500 0x10000000000000a000002000500
  (by unfold pairAllowed; decide) (by decide) v3
theorem v4 : pairValue d false 10 12 0x800000000000 0x20000400000400 = 0x20000400000000 := by decide +kernel
def p4 : Op d := withPairValue d false 10 12 0x800000000000 0x20000400000400 0x20000400000000
  (by unfold pairAllowed; decide) (by decide) v4
theorem v5 : pairValue d false 10 12 0x800000000000 0x60000200000c21 = 0x60000000000820 := by decide +kernel
def p5 : Op d := withPairValue d false 10 12 0x800000000000 0x60000200000c21 0x60000000000820
  (by unfold pairAllowed; decide) (by decide) v5
theorem v6 : pairValue d false 10 12 0x1000000000000 0x410000 = 0x0 := by decide +kernel
def p6 : Op d := withPairValue d false 10 12 0x1000000000000 0x410000 0x0
  (by unfold pairAllowed; decide) (by decide) v6
theorem v7 : pairValue d false 10 12 0x40000000000000000 0x41000a00000401 = 0x41000000000000 := by decide +kernel
def p7 : Op d := withPairValue d false 10 12 0x40000000000000000 0x41000a00000401 0x41000000000000
  (by unfold pairAllowed; decide) (by decide) v7
end ExactPair103
end Binary73.TypeBC.Data.C2
