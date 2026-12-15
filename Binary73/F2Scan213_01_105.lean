import Binary73.F2Check105
import Binary73.F2Tables101
import Binary73.F2Keys213_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem group213_11 : Binary73.F2E2.fs2_11.all (screen keys213 2 1 3) = true := by decide +kernel
theorem group213_12 : Binary73.F2E2.fs2_12.all (screen keys213 2 1 3) = true := by decide +kernel

#check group213_11
#check group213_12
#print axioms group213_11
#print axioms group213_12

end Binary73.F2E4
