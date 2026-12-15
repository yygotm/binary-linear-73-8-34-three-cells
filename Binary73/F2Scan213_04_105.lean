import Binary73.F2Check105
import Binary73.F2Tables101
import Binary73.F2Keys213_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem group213_15_0 : (Binary73.F2E2.fs2_15.take 1).all (screen keys213 2 1 3) = true := by decide +kernel
theorem group213_15_1 : ((Binary73.F2E2.fs2_15.drop 1).take 1).all (screen keys213 2 1 3) = true := by decide +kernel
theorem group213_15_2 : ((Binary73.F2E2.fs2_15.drop 2).take 1).all (screen keys213 2 1 3) = true := by decide +kernel
theorem group213_15_3 : (Binary73.F2E2.fs2_15.drop 3).all (screen keys213 2 1 3) = true := by decide +kernel
theorem group213_15 : Binary73.F2E2.fs2_15.all (screen keys213 2 1 3) = true :=
  four keys213 2 1 3 Binary73.F2E2.fs2_15 group213_15_0 group213_15_1 group213_15_2 group213_15_3
theorem group213_16_0 : (Binary73.F2E2.fs2_16.take 1).all (screen keys213 2 1 3) = true := by decide +kernel
theorem group213_16_1 : ((Binary73.F2E2.fs2_16.drop 1).take 1).all (screen keys213 2 1 3) = true := by decide +kernel
theorem group213_16_2 : ((Binary73.F2E2.fs2_16.drop 2).take 1).all (screen keys213 2 1 3) = true := by decide +kernel
theorem group213_16_3 : (Binary73.F2E2.fs2_16.drop 3).all (screen keys213 2 1 3) = true := by decide +kernel
theorem group213_16 : Binary73.F2E2.fs2_16.all (screen keys213 2 1 3) = true :=
  four keys213 2 1 3 Binary73.F2E2.fs2_16 group213_16_0 group213_16_1 group213_16_2 group213_16_3
theorem group213_17_0 : (Binary73.F2E2.fs2_17.take 1).all (screen keys213 2 1 3) = true := by decide +kernel
theorem group213_17_1 : ((Binary73.F2E2.fs2_17.drop 1).take 1).all (screen keys213 2 1 3) = true := by decide +kernel
theorem group213_17_2 : ((Binary73.F2E2.fs2_17.drop 2).take 1).all (screen keys213 2 1 3) = true := by decide +kernel
theorem group213_17_3 : (Binary73.F2E2.fs2_17.drop 3).all (screen keys213 2 1 3) = true := by decide +kernel
theorem group213_17 : Binary73.F2E2.fs2_17.all (screen keys213 2 1 3) = true :=
  four keys213 2 1 3 Binary73.F2E2.fs2_17 group213_17_0 group213_17_1 group213_17_2 group213_17_3

#check group213_15_0
#check group213_15_1
#check group213_15_2
#check group213_15_3
#check group213_15
#check group213_16_0
#check group213_16_1
#check group213_16_2
#check group213_16_3
#check group213_16
#check group213_17_0
#check group213_17_1
#check group213_17_2
#check group213_17_3
#check group213_17
#print axioms group213_15_0
#print axioms group213_15_1
#print axioms group213_15_2
#print axioms group213_15_3
#print axioms group213_15
#print axioms group213_16_0
#print axioms group213_16_1
#print axioms group213_16_2
#print axioms group213_16_3
#print axioms group213_16
#print axioms group213_17_0
#print axioms group213_17_1
#print axioms group213_17_2
#print axioms group213_17_3
#print axioms group213_17

end Binary73.F2E4
