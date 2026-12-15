import Binary73.F2Check105
import Binary73.F2Tables101
import Binary73.F2Keys214_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem group214_4_0 : (Binary73.F2E2.fs2_4.take 1).all (screen keys214 2 1 4) = true := by decide +kernel
theorem group214_4_1 : ((Binary73.F2E2.fs2_4.drop 1).take 1).all (screen keys214 2 1 4) = true := by decide +kernel
theorem group214_4_2 : ((Binary73.F2E2.fs2_4.drop 2).take 1).all (screen keys214 2 1 4) = true := by decide +kernel
theorem group214_4_3 : (Binary73.F2E2.fs2_4.drop 3).all (screen keys214 2 1 4) = true := by decide +kernel
theorem group214_4 : Binary73.F2E2.fs2_4.all (screen keys214 2 1 4) = true :=
  four keys214 2 1 4 Binary73.F2E2.fs2_4 group214_4_0 group214_4_1 group214_4_2 group214_4_3
theorem group214_13_0 : (Binary73.F2E2.fs2_13.take 1).all (screen keys214 2 1 4) = true := by decide +kernel
theorem group214_13_1 : ((Binary73.F2E2.fs2_13.drop 1).take 1).all (screen keys214 2 1 4) = true := by decide +kernel
theorem group214_13_2 : ((Binary73.F2E2.fs2_13.drop 2).take 1).all (screen keys214 2 1 4) = true := by decide +kernel
theorem group214_13_3 : (Binary73.F2E2.fs2_13.drop 3).all (screen keys214 2 1 4) = true := by decide +kernel
theorem group214_13 : Binary73.F2E2.fs2_13.all (screen keys214 2 1 4) = true :=
  four keys214 2 1 4 Binary73.F2E2.fs2_13 group214_13_0 group214_13_1 group214_13_2 group214_13_3
theorem group214_15_0 : (Binary73.F2E2.fs2_15.take 1).all (screen keys214 2 1 4) = true := by decide +kernel
theorem group214_15_1 : ((Binary73.F2E2.fs2_15.drop 1).take 1).all (screen keys214 2 1 4) = true := by decide +kernel
theorem group214_15_2 : ((Binary73.F2E2.fs2_15.drop 2).take 1).all (screen keys214 2 1 4) = true := by decide +kernel
theorem group214_15_3 : (Binary73.F2E2.fs2_15.drop 3).all (screen keys214 2 1 4) = true := by decide +kernel
theorem group214_15 : Binary73.F2E2.fs2_15.all (screen keys214 2 1 4) = true :=
  four keys214 2 1 4 Binary73.F2E2.fs2_15 group214_15_0 group214_15_1 group214_15_2 group214_15_3

#check group214_4_0
#check group214_4_1
#check group214_4_2
#check group214_4_3
#check group214_4
#check group214_13_0
#check group214_13_1
#check group214_13_2
#check group214_13_3
#check group214_13
#check group214_15_0
#check group214_15_1
#check group214_15_2
#check group214_15_3
#check group214_15
#print axioms group214_4_0
#print axioms group214_4_1
#print axioms group214_4_2
#print axioms group214_4_3
#print axioms group214_4
#print axioms group214_13_0
#print axioms group214_13_1
#print axioms group214_13_2
#print axioms group214_13_3
#print axioms group214_13
#print axioms group214_15_0
#print axioms group214_15_1
#print axioms group214_15_2
#print axioms group214_15_3
#print axioms group214_15

end Binary73.F2E4
