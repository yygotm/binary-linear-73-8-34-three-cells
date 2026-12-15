import Binary73.TypeBC.Data.C2.C2TrialTables.ExactCore
import Binary73.TypeBC.Data.C2.D
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

open Binary73.TypeBC.Replay.Prepared.Exact
namespace ExactPair3
theorem v0 : pairValue d false 2 4 0x200000000000000000000000000010000000000 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa = 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa := by decide +kernel
def p0 : Op d := withPairValue d false 2 4 0x200000000000000000000000000010000000000 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa
  (by unfold pairAllowed; decide) (by decide) v0
theorem v1 : pairValue d false 2 4 0x200000000000000000000000000110000000000 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa = 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa := by decide +kernel
def p1 : Op d := withPairValue d false 2 4 0x200000000000000000000000000110000000000 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa
  (by unfold pairAllowed; decide) (by decide) v1
theorem v2 : pairValue d false 2 4 0x1000000000000000000000000000880000000000 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa = 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa := by decide +kernel
def p2 : Op d := withPairValue d false 2 4 0x1000000000000000000000000000880000000000 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa
  (by unfold pairAllowed; decide) (by decide) v2
theorem v3 : pairValue d false 2 4 0x200000000000000000000000000010000000000000000 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa = 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa := by decide +kernel
def p3 : Op d := withPairValue d false 2 4 0x200000000000000000000000000010000000000000000 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa
  (by unfold pairAllowed; decide) (by decide) v3
theorem v4 : pairValue d false 2 4 0x200000000000000000000000000110000000000000000 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa = 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa := by decide +kernel
def p4 : Op d := withPairValue d false 2 4 0x200000000000000000000000000110000000000000000 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa
  (by unfold pairAllowed; decide) (by decide) v4
theorem v5 : pairValue d false 2 4 0x1000000000000000000000000000880000000000000000 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa = 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa := by decide +kernel
def p5 : Op d := withPairValue d false 2 4 0x1000000000000000000000000000880000000000000000 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa
  (by unfold pairAllowed; decide) (by decide) v5
theorem v6 : pairValue d false 2 4 0x1000001000000000000000000000080000080000000000 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa = 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa := by decide +kernel
def p6 : Op d := withPairValue d false 2 4 0x1000001000000000000000000000080000080000000000 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa
  (by unfold pairAllowed; decide) (by decide) v6
theorem v7 : pairValue d false 2 4 0x4000000000000000000000000000000000000000000000000000 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa = 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa := by decide +kernel
def p7 : Op d := withPairValue d false 2 4 0x4000000000000000000000000000000000000000000000000000 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa
  (by unfold pairAllowed; decide) (by decide) v7
end ExactPair3
end Binary73.TypeBC.Data.C2
