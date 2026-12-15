import Binary73.TypeBC.Data.C2.C2TrialTables.ExactCore
import Binary73.TypeBC.Data.C2.D
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

open Binary73.TypeBC.Replay.Prepared.Exact
namespace ExactPair12
theorem v0 : pairValue d false 3 12 0x200000000000000 0xf5f77500bb40dc1bafddfffbffbffddd03b05ebf7fdffffbdfa05ebf7fff7d7f = 0x55f77500bb40d81a07ddfffb7fafd5dd03a0581f5fdbf5515d005a0b6feb740b := by decide +kernel
def p0 : Op d := withPairValue d false 3 12 0x200000000000000 0xf5f77500bb40dc1bafddfffbffbffddd03b05ebf7fdffffbdfa05ebf7fff7d7f 0x55f77500bb40d81a07ddfffb7fafd5dd03a0581f5fdbf5515d005a0b6feb740b
  (by unfold pairAllowed; decide) (by decide) v0
theorem v1 : pairValue d false 3 12 0x1000000000000000000 0xf5f77500bb40dc1bafddfffbffbffddd03b05ebf7fdffffbdfa05ebf7fff7d7f = 0x55f77500bb40d81a07ddfffb7fafd5dd03a0581f5fdbf5515d005a0b6feb740b := by decide +kernel
def p1 : Op d := withPairValue d false 3 12 0x1000000000000000000 0xf5f77500bb40dc1bafddfffbffbffddd03b05ebf7fdffffbdfa05ebf7fff7d7f 0x55f77500bb40d81a07ddfffb7fafd5dd03a0581f5fdbf5515d005a0b6feb740b
  (by unfold pairAllowed; decide) (by decide) v1
theorem v2 : pairValue d false 3 12 0x4000000000000000000 0xf5f77500bb40dc1bafddfffbffbffddd03b05ebf7fdffffbdfa05ebf7fff7d7f = 0x55f77500bb40d81a07ddfffb7fafd5dd03a0581f5fdbf5515d005a0b6feb740b := by decide +kernel
def p2 : Op d := withPairValue d false 3 12 0x4000000000000000000 0xf5f77500bb40dc1bafddfffbffbffddd03b05ebf7fdffffbdfa05ebf7fff7d7f 0x55f77500bb40d81a07ddfffb7fafd5dd03a0581f5fdbf5515d005a0b6feb740b
  (by unfold pairAllowed; decide) (by decide) v2
theorem v3 : pairValue d false 3 12 0x800000000000000000000 0xf5f77500bb40dc1bafddfffbffbffddd03b05ebf7fdffffbdfa05ebf7fff7d7f = 0x55f77500bb40d81a07ddfffb7fafd5dd03a0581f5fdbf5515d005a0b6feb740b := by decide +kernel
def p3 : Op d := withPairValue d false 3 12 0x800000000000000000000 0xf5f77500bb40dc1bafddfffbffbffddd03b05ebf7fdffffbdfa05ebf7fff7d7f 0x55f77500bb40d81a07ddfffb7fafd5dd03a0581f5fdbf5515d005a0b6feb740b
  (by unfold pairAllowed; decide) (by decide) v3
theorem v4 : pairValue d false 3 12 0x800000004000000000000000000 0xf5f77500bb40dc1bafddfffbffbffddd03b05ebf7fdffffbdfa05ebf7fff7d7f = 0x55f77500bb40d81a07ddfffb7fafd5dd03a0581f5fdbf5515d005a0b6feb740b := by decide +kernel
def p4 : Op d := withPairValue d false 3 12 0x800000004000000000000000000 0xf5f77500bb40dc1bafddfffbffbffddd03b05ebf7fdffffbdfa05ebf7fff7d7f 0x55f77500bb40d81a07ddfffb7fafd5dd03a0581f5fdbf5515d005a0b6feb740b
  (by unfold pairAllowed; decide) (by decide) v4
theorem v5 : pairValue d false 3 13 0x200000000000000 0xf5f77500bb40dc1bafddfffbffbffddd03b05ebf7fdffffbdfa05ebf7fff7d7f = 0x55f77500bb40d81a07ddfffb7fafd5dd03a0581f5fdbf5515d005a0b6feb740b := by decide +kernel
def p5 : Op d := withPairValue d false 3 13 0x200000000000000 0xf5f77500bb40dc1bafddfffbffbffddd03b05ebf7fdffffbdfa05ebf7fff7d7f 0x55f77500bb40d81a07ddfffb7fafd5dd03a0581f5fdbf5515d005a0b6feb740b
  (by unfold pairAllowed; decide) (by decide) v5
theorem v6 : pairValue d false 3 13 0x1000000000000000000 0xf5f77500bb40dc1bafddfffbffbffddd03b05ebf7fdffffbdfa05ebf7fff7d7f = 0x55f77500bb40d81a07ddfffb7fafd5dd03a0581f5fdbf5515d005a0b6feb740b := by decide +kernel
def p6 : Op d := withPairValue d false 3 13 0x1000000000000000000 0xf5f77500bb40dc1bafddfffbffbffddd03b05ebf7fdffffbdfa05ebf7fff7d7f 0x55f77500bb40d81a07ddfffb7fafd5dd03a0581f5fdbf5515d005a0b6feb740b
  (by unfold pairAllowed; decide) (by decide) v6
theorem v7 : pairValue d false 3 13 0x4000000000000000000 0xf5f77500bb40dc1bafddfffbffbffddd03b05ebf7fdffffbdfa05ebf7fff7d7f = 0x55f77500bb40d81a07ddfffb7fafd5dd03a0581f5fdbf5515d005a0b6feb740b := by decide +kernel
def p7 : Op d := withPairValue d false 3 13 0x4000000000000000000 0xf5f77500bb40dc1bafddfffbffbffddd03b05ebf7fdffffbdfa05ebf7fff7d7f 0x55f77500bb40d81a07ddfffb7fafd5dd03a0581f5fdbf5515d005a0b6feb740b
  (by unfold pairAllowed; decide) (by decide) v7
end ExactPair12
end Binary73.TypeBC.Data.C2
