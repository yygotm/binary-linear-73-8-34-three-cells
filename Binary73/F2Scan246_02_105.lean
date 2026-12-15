import Binary73.F2Check105
import Binary73.F2Tables101
import Binary73.F2Keys246_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem group246_0_0 : (Binary73.F2E2.fs2_0.take 1).all (screen keys246 2 4 6) = true := by decide +kernel
theorem group246_0_1 : ((Binary73.F2E2.fs2_0.drop 1).take 1).all (screen keys246 2 4 6) = true := by decide +kernel
theorem group246_0_2 : ((Binary73.F2E2.fs2_0.drop 2).take 1).all (screen keys246 2 4 6) = true := by decide +kernel
theorem group246_0_3 : (Binary73.F2E2.fs2_0.drop 3).all (screen keys246 2 4 6) = true := by decide +kernel
theorem group246_0 : Binary73.F2E2.fs2_0.all (screen keys246 2 4 6) = true :=
  four keys246 2 4 6 Binary73.F2E2.fs2_0 group246_0_0 group246_0_1 group246_0_2 group246_0_3
theorem group246_2_0 : (Binary73.F2E2.fs2_2.take 1).all (screen keys246 2 4 6) = true := by decide +kernel
theorem group246_2_1 : ((Binary73.F2E2.fs2_2.drop 1).take 1).all (screen keys246 2 4 6) = true := by decide +kernel
theorem group246_2_2 : ((Binary73.F2E2.fs2_2.drop 2).take 1).all (screen keys246 2 4 6) = true := by decide +kernel
theorem group246_2_3 : (Binary73.F2E2.fs2_2.drop 3).all (screen keys246 2 4 6) = true := by decide +kernel
theorem group246_2 : Binary73.F2E2.fs2_2.all (screen keys246 2 4 6) = true :=
  four keys246 2 4 6 Binary73.F2E2.fs2_2 group246_2_0 group246_2_1 group246_2_2 group246_2_3
theorem group246_3_0 : (Binary73.F2E2.fs2_3.take 1).all (screen keys246 2 4 6) = true := by decide +kernel
theorem group246_3_1 : ((Binary73.F2E2.fs2_3.drop 1).take 1).all (screen keys246 2 4 6) = true := by decide +kernel
theorem group246_3_2 : ((Binary73.F2E2.fs2_3.drop 2).take 1).all (screen keys246 2 4 6) = true := by decide +kernel
theorem group246_3_3 : (Binary73.F2E2.fs2_3.drop 3).all (screen keys246 2 4 6) = true := by decide +kernel
theorem group246_3 : Binary73.F2E2.fs2_3.all (screen keys246 2 4 6) = true :=
  four keys246 2 4 6 Binary73.F2E2.fs2_3 group246_3_0 group246_3_1 group246_3_2 group246_3_3

#check group246_0_0
#check group246_0_1
#check group246_0_2
#check group246_0_3
#check group246_0
#check group246_2_0
#check group246_2_1
#check group246_2_2
#check group246_2_3
#check group246_2
#check group246_3_0
#check group246_3_1
#check group246_3_2
#check group246_3_3
#check group246_3
#print axioms group246_0_0
#print axioms group246_0_1
#print axioms group246_0_2
#print axioms group246_0_3
#print axioms group246_0
#print axioms group246_2_0
#print axioms group246_2_1
#print axioms group246_2_2
#print axioms group246_2_3
#print axioms group246_2
#print axioms group246_3_0
#print axioms group246_3_1
#print axioms group246_3_2
#print axioms group246_3_3
#print axioms group246_3

end Binary73.F2E4
