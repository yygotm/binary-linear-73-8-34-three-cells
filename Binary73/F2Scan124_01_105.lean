import Binary73.F2Check105
import Binary73.F2Tables101
import Binary73.F2Keys124_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem group124_11 : Binary73.F2E2.fs1_11.all (screen keys124 1 2 4) = true := by decide +kernel
theorem group124_12 : Binary73.F2E2.fs1_12.all (screen keys124 1 2 4) = true := by decide +kernel
theorem group124_13 : Binary73.F2E2.fs1_13.all (screen keys124 1 2 4) = true := by decide +kernel
theorem group124_14 : Binary73.F2E2.fs1_14.all (screen keys124 1 2 4) = true := by decide +kernel
theorem group124_17 : Binary73.F2E2.fs1_17.all (screen keys124 1 2 4) = true := by decide +kernel
theorem group124_20 : Binary73.F2E2.fs1_20.all (screen keys124 1 2 4) = true := by decide +kernel
theorem group124_21 : Binary73.F2E2.fs1_21.all (screen keys124 1 2 4) = true := by decide +kernel

#check group124_11
#check group124_12
#check group124_13
#check group124_14
#check group124_17
#check group124_20
#check group124_21
#print axioms group124_11
#print axioms group124_12
#print axioms group124_13
#print axioms group124_14
#print axioms group124_17
#print axioms group124_20
#print axioms group124_21

end Binary73.F2E4
