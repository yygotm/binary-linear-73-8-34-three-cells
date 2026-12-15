import Binary73.F2Check105
import Binary73.F2Tables101
import Binary73.F2Keys214_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem group214_11 : Binary73.F2E2.fs2_11.all (screen keys214 2 1 4) = true := by decide +kernel
theorem group214_12 : Binary73.F2E2.fs2_12.all (screen keys214 2 1 4) = true := by decide +kernel

#check group214_11
#check group214_12
#print axioms group214_11
#print axioms group214_12

end Binary73.F2E4
