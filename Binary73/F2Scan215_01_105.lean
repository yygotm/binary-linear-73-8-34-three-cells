import Binary73.F2Check105
import Binary73.F2Tables101
import Binary73.F2Keys215_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem group215_11 : Binary73.F2E2.fs2_11.all (screen keys215 2 1 5) = true := by decide +kernel
theorem group215_12 : Binary73.F2E2.fs2_12.all (screen keys215 2 1 5) = true := by decide +kernel

#check group215_11
#check group215_12
#print axioms group215_11
#print axioms group215_12

end Binary73.F2E4
