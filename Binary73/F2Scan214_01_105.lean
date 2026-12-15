import Binary73.F2Check105
import Binary73.F2Tables101
import Binary73.F2Keys214_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem group214_1 : Binary73.F2E2.fs2_1.all (screen keys214 2 1 4) = true := by decide +kernel
theorem group214_5 : Binary73.F2E2.fs2_5.all (screen keys214 2 1 4) = true := by decide +kernel
theorem group214_6 : Binary73.F2E2.fs2_6.all (screen keys214 2 1 4) = true := by decide +kernel
theorem group214_7 : Binary73.F2E2.fs2_7.all (screen keys214 2 1 4) = true := by decide +kernel
theorem group214_8 : Binary73.F2E2.fs2_8.all (screen keys214 2 1 4) = true := by decide +kernel
theorem group214_9 : Binary73.F2E2.fs2_9.all (screen keys214 2 1 4) = true := by decide +kernel
theorem group214_10 : Binary73.F2E2.fs2_10.all (screen keys214 2 1 4) = true := by decide +kernel

#check group214_1
#check group214_5
#check group214_6
#check group214_7
#check group214_8
#check group214_9
#check group214_10
#print axioms group214_1
#print axioms group214_5
#print axioms group214_6
#print axioms group214_7
#print axioms group214_8
#print axioms group214_9
#print axioms group214_10

end Binary73.F2E4
