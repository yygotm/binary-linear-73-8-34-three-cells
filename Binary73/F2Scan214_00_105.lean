import Binary73.F2Check105
import Binary73.F2Tables101
import Binary73.F2Keys214_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem group214_14_0 : (Binary73.F2E2.fs2_14.take 1).all (screen keys214 2 1 4) = true := by decide +kernel
theorem group214_14_1 : ((Binary73.F2E2.fs2_14.drop 1).take 1).all (screen keys214 2 1 4) = true := by decide +kernel
theorem group214_14_2 : ((Binary73.F2E2.fs2_14.drop 2).take 1).all (screen keys214 2 1 4) = true := by decide +kernel
theorem group214_14_3 : (Binary73.F2E2.fs2_14.drop 3).all (screen keys214 2 1 4) = true := by decide +kernel
theorem group214_14 : Binary73.F2E2.fs2_14.all (screen keys214 2 1 4) = true :=
  four keys214 2 1 4 Binary73.F2E2.fs2_14 group214_14_0 group214_14_1 group214_14_2 group214_14_3

#check group214_14_0
#check group214_14_1
#check group214_14_2
#check group214_14_3
#check group214_14
#print axioms group214_14_0
#print axioms group214_14_1
#print axioms group214_14_2
#print axioms group214_14_3
#print axioms group214_14

end Binary73.F2E4
