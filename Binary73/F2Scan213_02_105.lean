import Binary73.F2Check105
import Binary73.F2Tables101
import Binary73.F2Keys213_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem group213_0_0 : (Binary73.F2E2.fs2_0.take 1).all (screen keys213 2 1 3) = true := by decide +kernel
theorem group213_0_1 : ((Binary73.F2E2.fs2_0.drop 1).take 1).all (screen keys213 2 1 3) = true := by decide +kernel
theorem group213_0_2 : ((Binary73.F2E2.fs2_0.drop 2).take 1).all (screen keys213 2 1 3) = true := by decide +kernel
theorem group213_0_3 : (Binary73.F2E2.fs2_0.drop 3).all (screen keys213 2 1 3) = true := by decide +kernel
theorem group213_0 : Binary73.F2E2.fs2_0.all (screen keys213 2 1 3) = true :=
  four keys213 2 1 3 Binary73.F2E2.fs2_0 group213_0_0 group213_0_1 group213_0_2 group213_0_3
theorem group213_2_0 : (Binary73.F2E2.fs2_2.take 1).all (screen keys213 2 1 3) = true := by decide +kernel
theorem group213_2_1 : ((Binary73.F2E2.fs2_2.drop 1).take 1).all (screen keys213 2 1 3) = true := by decide +kernel
theorem group213_2_2 : ((Binary73.F2E2.fs2_2.drop 2).take 1).all (screen keys213 2 1 3) = true := by decide +kernel
theorem group213_2_3 : (Binary73.F2E2.fs2_2.drop 3).all (screen keys213 2 1 3) = true := by decide +kernel
theorem group213_2 : Binary73.F2E2.fs2_2.all (screen keys213 2 1 3) = true :=
  four keys213 2 1 3 Binary73.F2E2.fs2_2 group213_2_0 group213_2_1 group213_2_2 group213_2_3
theorem group213_3_0 : (Binary73.F2E2.fs2_3.take 1).all (screen keys213 2 1 3) = true := by decide +kernel
theorem group213_3_1 : ((Binary73.F2E2.fs2_3.drop 1).take 1).all (screen keys213 2 1 3) = true := by decide +kernel
theorem group213_3_2 : ((Binary73.F2E2.fs2_3.drop 2).take 1).all (screen keys213 2 1 3) = true := by decide +kernel
theorem group213_3_3 : (Binary73.F2E2.fs2_3.drop 3).all (screen keys213 2 1 3) = true := by decide +kernel
theorem group213_3 : Binary73.F2E2.fs2_3.all (screen keys213 2 1 3) = true :=
  four keys213 2 1 3 Binary73.F2E2.fs2_3 group213_3_0 group213_3_1 group213_3_2 group213_3_3

#check group213_0_0
#check group213_0_1
#check group213_0_2
#check group213_0_3
#check group213_0
#check group213_2_0
#check group213_2_1
#check group213_2_2
#check group213_2_3
#check group213_2
#check group213_3_0
#check group213_3_1
#check group213_3_2
#check group213_3_3
#check group213_3
#print axioms group213_0_0
#print axioms group213_0_1
#print axioms group213_0_2
#print axioms group213_0_3
#print axioms group213_0
#print axioms group213_2_0
#print axioms group213_2_1
#print axioms group213_2_2
#print axioms group213_2_3
#print axioms group213_2
#print axioms group213_3_0
#print axioms group213_3_1
#print axioms group213_3_2
#print axioms group213_3_3
#print axioms group213_3

end Binary73.F2E4
