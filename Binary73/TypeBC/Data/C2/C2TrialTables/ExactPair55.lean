import Binary73.TypeBC.Data.C2.C2TrialTables.ExactCore
import Binary73.TypeBC.Data.C2.D
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

open Binary73.TypeBC.Replay.Prepared.Exact
namespace ExactPair55
theorem v0 : pairValue d false 6 5 0x800000000000008000000000000200400000 0x66cc00000066012010008104002041000410008242 = 0x448800000066012000008104002000000000008202 := by decide +kernel
def p0 : Op d := withPairValue d false 6 5 0x800000000000008000000000000200400000 0x66cc00000066012010008104002041000410008242 0x448800000066012000008104002000000000008202
  (by unfold pairAllowed; decide) (by decide) v0
theorem v1 : pairValue d false 6 5 0x800000000000008000000000000200400000 0x1fecc000133fe012111008105002241000512008242 = 0x15488000111fe012100008105002200000002008202 := by decide +kernel
def p1 : Op d := withPairValue d false 6 5 0x800000000000008000000000000200400000 0x1fecc000133fe012111008105002241000512008242 0x15488000111fe012100008105002200000002008202
  (by unfold pairAllowed; decide) (by decide) v1
theorem v2 : pairValue d false 6 10 0x40000000000000 0x5ffffffffffffbfe57ffffff7fefd7ffffeff95fdffbf5557d5ffb4befebf68b = 0xa088aff44bf23e45022000400400222fc4fa14080200004205fa14080008280 := by decide +kernel
def p2 : Op d := withPairValue d false 6 10 0x40000000000000 0x5ffffffffffffbfe57ffffff7fefd7ffffeff95fdffbf5557d5ffb4befebf68b 0xa088aff44bf23e45022000400400222fc4fa14080200004205fa14080008280
  (by unfold pairAllowed; decide) (by decide) v2
theorem v3 : pairValue d false 6 10 0x40000000000000000 0x5ffffffffffffbfe57ffffff7fefd7ffffeff95fdffbf5557d5ffb4befebf68b = 0xa088aff44bf23e45022000400400222fc4fa14080200004205fa14080008280 := by decide +kernel
def p3 : Op d := withPairValue d false 6 10 0x40000000000000000 0x5ffffffffffffbfe57ffffff7fefd7ffffeff95fdffbf5557d5ffb4befebf68b 0xa088aff44bf23e45022000400400222fc4fa14080200004205fa14080008280
  (by unfold pairAllowed; decide) (by decide) v3
theorem v4 : pairValue d false 6 12 0x40000000000000 0xf5f77500bb40dc1bafddfffbffbffddd03b05ebf7fdffffbdfa05ebf7fff7d7f = 0xa000000000000401a800000080102800001006a020040aaa82a004b410140974 := by decide +kernel
def p4 : Op d := withPairValue d false 6 12 0x40000000000000 0xf5f77500bb40dc1bafddfffbffbffddd03b05ebf7fdffffbdfa05ebf7fff7d7f 0xa000000000000401a800000080102800001006a020040aaa82a004b410140974
  (by unfold pairAllowed; decide) (by decide) v4
theorem v5 : pairValue d false 6 12 0x40000000000000000 0xf5f77500bb40dc1bafddfffbffbffddd03b05ebf7fdffffbdfa05ebf7fff7d7f = 0xa000000000000401a800000080102800001006a020040aaa82a004b410140974 := by decide +kernel
def p5 : Op d := withPairValue d false 6 12 0x40000000000000000 0xf5f77500bb40dc1bafddfffbffbffddd03b05ebf7fdffffbdfa05ebf7fff7d7f 0xa000000000000401a800000080102800001006a020040aaa82a004b410140974
  (by unfold pairAllowed; decide) (by decide) v5
theorem v6 : pairValue d false 6 13 0x40000000000000 0xf5f77500bb40dc1bafddfffbffbffddd03b05ebf7fdffffbdfa05ebf7fff7d7f = 0xa000000000000401a800000080102800001006a020040aaa82a004b410140974 := by decide +kernel
def p6 : Op d := withPairValue d false 6 13 0x40000000000000 0xf5f77500bb40dc1bafddfffbffbffddd03b05ebf7fdffffbdfa05ebf7fff7d7f 0xa000000000000401a800000080102800001006a020040aaa82a004b410140974
  (by unfold pairAllowed; decide) (by decide) v6
theorem v7 : pairValue d false 6 13 0x40000000000000000 0xf5f77500bb40dc1bafddfffbffbffddd03b05ebf7fdffffbdfa05ebf7fff7d7f = 0xa000000000000401a800000080102800001006a020040aaa82a004b410140974 := by decide +kernel
def p7 : Op d := withPairValue d false 6 13 0x40000000000000000 0xf5f77500bb40dc1bafddfffbffbffddd03b05ebf7fdffffbdfa05ebf7fff7d7f 0xa000000000000401a800000080102800001006a020040aaa82a004b410140974
  (by unfold pairAllowed; decide) (by decide) v7
end ExactPair55
end Binary73.TypeBC.Data.C2
