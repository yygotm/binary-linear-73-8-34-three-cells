import Binary73.F2Check105
import Binary73.F2Tables101
import Binary73.F2Keys124_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem group124_2 : Binary73.F2E2.fs1_2.all (screen keys124 1 2 4) = true := by decide +kernel
theorem group124_3 : Binary73.F2E2.fs1_3.all (screen keys124 1 2 4) = true := by decide +kernel
theorem group124_4 : Binary73.F2E2.fs1_4.all (screen keys124 1 2 4) = true := by decide +kernel
theorem group124_5 : Binary73.F2E2.fs1_5.all (screen keys124 1 2 4) = true := by decide +kernel
theorem group124_6 : Binary73.F2E2.fs1_6.all (screen keys124 1 2 4) = true := by decide +kernel
theorem group124_9 : Binary73.F2E2.fs1_9.all (screen keys124 1 2 4) = true := by decide +kernel
theorem group124_10 : Binary73.F2E2.fs1_10.all (screen keys124 1 2 4) = true := by decide +kernel

#check group124_2
#check group124_3
#check group124_4
#check group124_5
#check group124_6
#check group124_9
#check group124_10
#print axioms group124_2
#print axioms group124_3
#print axioms group124_4
#print axioms group124_5
#print axioms group124_6
#print axioms group124_9
#print axioms group124_10

end Binary73.F2E4
