import Binary73.F2Check105
import Binary73.F2Tables101
import Binary73.F2Keys214_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem group214_16_0 : (Binary73.F2E2.fs2_16.take 1).all (screen keys214 2 1 4) = true := by decide +kernel
theorem group214_16_1 : ((Binary73.F2E2.fs2_16.drop 1).take 1).all (screen keys214 2 1 4) = true := by decide +kernel
theorem group214_16_2 : ((Binary73.F2E2.fs2_16.drop 2).take 1).all (screen keys214 2 1 4) = true := by decide +kernel
theorem group214_16_3 : (Binary73.F2E2.fs2_16.drop 3).all (screen keys214 2 1 4) = true := by decide +kernel
theorem group214_16 : Binary73.F2E2.fs2_16.all (screen keys214 2 1 4) = true :=
  four keys214 2 1 4 Binary73.F2E2.fs2_16 group214_16_0 group214_16_1 group214_16_2 group214_16_3
theorem group214_17_0 : (Binary73.F2E2.fs2_17.take 1).all (screen keys214 2 1 4) = true := by decide +kernel
theorem group214_17_1 : ((Binary73.F2E2.fs2_17.drop 1).take 1).all (screen keys214 2 1 4) = true := by decide +kernel
theorem group214_17_2 : ((Binary73.F2E2.fs2_17.drop 2).take 1).all (screen keys214 2 1 4) = true := by decide +kernel
theorem group214_17_3 : (Binary73.F2E2.fs2_17.drop 3).all (screen keys214 2 1 4) = true := by decide +kernel
theorem group214_17 : Binary73.F2E2.fs2_17.all (screen keys214 2 1 4) = true :=
  four keys214 2 1 4 Binary73.F2E2.fs2_17 group214_17_0 group214_17_1 group214_17_2 group214_17_3

#check group214_16_0
#check group214_16_1
#check group214_16_2
#check group214_16_3
#check group214_16
#check group214_17_0
#check group214_17_1
#check group214_17_2
#check group214_17_3
#check group214_17
#print axioms group214_16_0
#print axioms group214_16_1
#print axioms group214_16_2
#print axioms group214_16_3
#print axioms group214_16
#print axioms group214_17_0
#print axioms group214_17_1
#print axioms group214_17_2
#print axioms group214_17_3
#print axioms group214_17

end Binary73.F2E4
