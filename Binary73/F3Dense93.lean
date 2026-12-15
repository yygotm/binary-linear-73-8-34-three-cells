import Binary73.F3Bands93

namespace Binary73.F3T5

set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

theorem pass_1_0 : bandOK 1 0 = true := by decide +kernel

#check pass_1_0
#print axioms pass_1_0

end Binary73.F3T5
