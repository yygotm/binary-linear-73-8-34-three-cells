import Binary73.TypeBC.Data.C2.C2TrialTables.ExactCore
import Binary73.TypeBC.Data.C2.D
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

open Binary73.TypeBC.Replay.Prepared.Exact
namespace ExactPair7
theorem v0 : pairValue d false 3 5 0x4020000000000001004000000000000000000000000000000 0x42240108000042900000240108912112008400002148000012008448 = 0x40200100000040800000200100802010008000002040000010008040 := by decide +kernel
def p0 : Op d := withPairValue d false 3 5 0x4020000000000001004000000000000000000000000000000 0x42240108000042900000240108912112008400002148000012008448 0x40200100000040800000200100802010008000002040000010008040
  (by unfold pairAllowed; decide) (by decide) v0
theorem v1 : pairValue d false 3 5 0x4000000040000000800000010000000000000000000000000000000 0x204000a000202100000040808140102000400000108000002000408 = 0x0 := by decide +kernel
def p1 : Op d := withPairValue d false 3 5 0x4000000040000000800000010000000000000000000000000000000 0x204000a000202100000040808140102000400000108000002000408 0x0
  (by unfold pairAllowed; decide) (by decide) v1
theorem v2 : pairValue d false 3 5 0x4000004060000000800001014000000000000000000000000000000 0x2240008000002900000240008910112000400000148000012000448 = 0x200000000000800000200000800010000000000040000010000040 := by decide +kernel
def p2 : Op d := withPairValue d false 3 5 0x4000004060000000800001014000000000000000000000000000000 0x2240008000002900000240008910112000400000148000012000448 0x200000000000800000200000800010000000000040000010000040
  (by unfold pairAllowed; decide) (by decide) v2
theorem v3 : pairValue d false 3 6 0x4020000000000001004000000000000000000000000000000 0x2000000000002000000001400000100000000020208200405 = 0x400000000000000000000000004 := by decide +kernel
def p3 : Op d := withPairValue d false 3 6 0x4020000000000001004000000000000000000000000000000 0x2000000000002000000001400000100000000020208200405 0x400000000000000000000000004
  (by unfold pairAllowed; decide) (by decide) v3
theorem v4 : pairValue d false 3 7 0x40000 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff = 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa := by decide +kernel
def p4 : Op d := withPairValue d false 3 7 0x40000 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa
  (by unfold pairAllowed; decide) (by decide) v4
theorem v5 : pairValue d false 3 7 0x2000000 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff = 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa := by decide +kernel
def p5 : Op d := withPairValue d false 3 7 0x2000000 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa
  (by unfold pairAllowed; decide) (by decide) v5
theorem v6 : pairValue d false 3 7 0x10000000000 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff = 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa := by decide +kernel
def p6 : Op d := withPairValue d false 3 7 0x10000000000 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa
  (by unfold pairAllowed; decide) (by decide) v6
theorem v7 : pairValue d false 3 7 0x200000000000000 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa = 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 := by decide +kernel
def p7 : Op d := withPairValue d false 3 7 0x200000000000000 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00
  (by unfold pairAllowed; decide) (by decide) v7
end ExactPair7
end Binary73.TypeBC.Data.C2
