import Binary73.F3Bands98

namespace Binary73.F3T0

set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

theorem pass_9_3 : bandOK 9 3 = true := by decide +kernel

#check pass_9_3
#print axioms pass_9_3

end Binary73.F3T0
