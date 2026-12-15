import Binary73.F2Check105
import Binary73.F2Tables101
import Binary73.F2Keys124_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem group124_0_0 : (Binary73.F2E2.fs1_0.take 1).all (screen keys124 1 2 4) = true := by decide +kernel
theorem group124_0_1 : ((Binary73.F2E2.fs1_0.drop 1).take 1).all (screen keys124 1 2 4) = true := by decide +kernel
theorem group124_0_2 : ((Binary73.F2E2.fs1_0.drop 2).take 1).all (screen keys124 1 2 4) = true := by decide +kernel
theorem group124_0_3 : (Binary73.F2E2.fs1_0.drop 3).all (screen keys124 1 2 4) = true := by decide +kernel
theorem group124_0 : Binary73.F2E2.fs1_0.all (screen keys124 1 2 4) = true :=
  four keys124 1 2 4 Binary73.F2E2.fs1_0 group124_0_0 group124_0_1 group124_0_2 group124_0_3
theorem group124_1_0 : (Binary73.F2E2.fs1_1.take 1).all (screen keys124 1 2 4) = true := by decide +kernel
theorem group124_1_1 : ((Binary73.F2E2.fs1_1.drop 1).take 1).all (screen keys124 1 2 4) = true := by decide +kernel
theorem group124_1_2 : ((Binary73.F2E2.fs1_1.drop 2).take 1).all (screen keys124 1 2 4) = true := by decide +kernel
theorem group124_1_3 : (Binary73.F2E2.fs1_1.drop 3).all (screen keys124 1 2 4) = true := by decide +kernel
theorem group124_1 : Binary73.F2E2.fs1_1.all (screen keys124 1 2 4) = true :=
  four keys124 1 2 4 Binary73.F2E2.fs1_1 group124_1_0 group124_1_1 group124_1_2 group124_1_3
theorem group124_7_0 : (Binary73.F2E2.fs1_7.take 1).all (screen keys124 1 2 4) = true := by decide +kernel
theorem group124_7_1 : ((Binary73.F2E2.fs1_7.drop 1).take 1).all (screen keys124 1 2 4) = true := by decide +kernel
theorem group124_7_2 : ((Binary73.F2E2.fs1_7.drop 2).take 1).all (screen keys124 1 2 4) = true := by decide +kernel
theorem group124_7_3 : (Binary73.F2E2.fs1_7.drop 3).all (screen keys124 1 2 4) = true := by decide +kernel
theorem group124_7 : Binary73.F2E2.fs1_7.all (screen keys124 1 2 4) = true :=
  four keys124 1 2 4 Binary73.F2E2.fs1_7 group124_7_0 group124_7_1 group124_7_2 group124_7_3

#check group124_0_0
#check group124_0_1
#check group124_0_2
#check group124_0_3
#check group124_0
#check group124_1_0
#check group124_1_1
#check group124_1_2
#check group124_1_3
#check group124_1
#check group124_7_0
#check group124_7_1
#check group124_7_2
#check group124_7_3
#check group124_7
#print axioms group124_0_0
#print axioms group124_0_1
#print axioms group124_0_2
#print axioms group124_0_3
#print axioms group124_0
#print axioms group124_1_0
#print axioms group124_1_1
#print axioms group124_1_2
#print axioms group124_1_3
#print axioms group124_1
#print axioms group124_7_0
#print axioms group124_7_1
#print axioms group124_7_2
#print axioms group124_7_3
#print axioms group124_7

end Binary73.F2E4
