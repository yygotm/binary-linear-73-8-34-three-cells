import Binary73.TypeBC.Data.C2.C2TrialTables.ExactCore
import Binary73.TypeBC.Data.C2.D
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

open Binary73.TypeBC.Replay.Prepared.Exact
namespace ExactPair11
theorem v0 : pairValue d false 3 10 0x4000000000000000000 0xf5f77500bb40dc1bafddfffbffbffddd03b05ebf7fdffffbdfa05ebf7fff7d7f = 0xa000000000000401a800000080102800001006a020040aaa82a004b410140974 := by decide +kernel
def p0 : Op d := withPairValue d false 3 10 0x4000000000000000000 0xf5f77500bb40dc1bafddfffbffbffddd03b05ebf7fdffffbdfa05ebf7fff7d7f 0xa000000000000401a800000080102800001006a020040aaa82a004b410140974
  (by unfold pairAllowed; decide) (by decide) v0
theorem v1 : pairValue d false 3 10 0x800000000000000000000 0xf5f77500bb40dc1bafddfffbffbffddd03b05ebf7fdffffbdfa05ebf7fff7d7f = 0xa000000000000401a800000080102800001006a020040aaa82a004b410140974 := by decide +kernel
def p1 : Op d := withPairValue d false 3 10 0x800000000000000000000 0xf5f77500bb40dc1bafddfffbffbffddd03b05ebf7fdffffbdfa05ebf7fff7d7f 0xa000000000000401a800000080102800001006a020040aaa82a004b410140974
  (by unfold pairAllowed; decide) (by decide) v1
theorem v2 : pairValue d false 3 10 0x800000004000000000000000000 0xf5f77500bb40dc1bafddfffbffbffddd03b05ebf7fdffffbdfa05ebf7fff7d7f = 0xa000000000000401a800000080102800001006a020040aaa82a004b410140974 := by decide +kernel
def p2 : Op d := withPairValue d false 3 10 0x800000004000000000000000000 0xf5f77500bb40dc1bafddfffbffbffddd03b05ebf7fdffffbdfa05ebf7fff7d7f 0xa000000000000401a800000080102800001006a020040aaa82a004b410140974
  (by unfold pairAllowed; decide) (by decide) v2
theorem v3 : pairValue d false 3 11 0x200000000000000 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff = 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 := by decide +kernel
def p3 : Op d := withPairValue d false 3 11 0x200000000000000 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00
  (by unfold pairAllowed; decide) (by decide) v3
theorem v4 : pairValue d false 3 11 0x1000000000000000000 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff = 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 := by decide +kernel
def p4 : Op d := withPairValue d false 3 11 0x1000000000000000000 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00
  (by unfold pairAllowed; decide) (by decide) v4
theorem v5 : pairValue d false 3 11 0x4000000000000000000 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff = 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 := by decide +kernel
def p5 : Op d := withPairValue d false 3 11 0x4000000000000000000 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00
  (by unfold pairAllowed; decide) (by decide) v5
theorem v6 : pairValue d false 3 11 0x800000000000000000000 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff = 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 := by decide +kernel
def p6 : Op d := withPairValue d false 3 11 0x800000000000000000000 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00
  (by unfold pairAllowed; decide) (by decide) v6
theorem v7 : pairValue d false 3 11 0x800000004000000000000000000 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff = 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 := by decide +kernel
def p7 : Op d := withPairValue d false 3 11 0x800000004000000000000000000 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00
  (by unfold pairAllowed; decide) (by decide) v7
end ExactPair11
end Binary73.TypeBC.Data.C2
