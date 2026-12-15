import Binary73.F3Bands97

namespace Binary73.F3T1

set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

theorem pass_4_0 : bandOK 4 0 = true := by decide +kernel

#check pass_4_0
#print axioms pass_4_0

end Binary73.F3T1
