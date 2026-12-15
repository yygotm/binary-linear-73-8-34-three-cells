import Binary73.F2Check105
import Binary73.F2Tables101
import Binary73.F2Keys213_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem group213_1 : Binary73.F2E2.fs2_1.all (screen keys213 2 1 3) = true := by decide +kernel
theorem group213_5 : Binary73.F2E2.fs2_5.all (screen keys213 2 1 3) = true := by decide +kernel
theorem group213_6 : Binary73.F2E2.fs2_6.all (screen keys213 2 1 3) = true := by decide +kernel
theorem group213_7 : Binary73.F2E2.fs2_7.all (screen keys213 2 1 3) = true := by decide +kernel
theorem group213_8 : Binary73.F2E2.fs2_8.all (screen keys213 2 1 3) = true := by decide +kernel
theorem group213_9 : Binary73.F2E2.fs2_9.all (screen keys213 2 1 3) = true := by decide +kernel
theorem group213_10 : Binary73.F2E2.fs2_10.all (screen keys213 2 1 3) = true := by decide +kernel

#check group213_1
#check group213_5
#check group213_6
#check group213_7
#check group213_8
#check group213_9
#check group213_10
#print axioms group213_1
#print axioms group213_5
#print axioms group213_6
#print axioms group213_7
#print axioms group213_8
#print axioms group213_9
#print axioms group213_10

end Binary73.F2E4
