import Binary73.F2Check105
import Binary73.F2Tables101
import Binary73.F2Keys246_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem group246_15_0 : (Binary73.F2E2.fs2_15.take 1).all (screen keys246 2 4 6) = true := by decide +kernel
theorem group246_15_1 : ((Binary73.F2E2.fs2_15.drop 1).take 1).all (screen keys246 2 4 6) = true := by decide +kernel
theorem group246_15_2 : ((Binary73.F2E2.fs2_15.drop 2).take 1).all (screen keys246 2 4 6) = true := by decide +kernel
theorem group246_15_3 : (Binary73.F2E2.fs2_15.drop 3).all (screen keys246 2 4 6) = true := by decide +kernel
theorem group246_15 : Binary73.F2E2.fs2_15.all (screen keys246 2 4 6) = true :=
  four keys246 2 4 6 Binary73.F2E2.fs2_15 group246_15_0 group246_15_1 group246_15_2 group246_15_3
theorem group246_16_0 : (Binary73.F2E2.fs2_16.take 1).all (screen keys246 2 4 6) = true := by decide +kernel
theorem group246_16_1 : ((Binary73.F2E2.fs2_16.drop 1).take 1).all (screen keys246 2 4 6) = true := by decide +kernel
theorem group246_16_2 : ((Binary73.F2E2.fs2_16.drop 2).take 1).all (screen keys246 2 4 6) = true := by decide +kernel
theorem group246_16_3 : (Binary73.F2E2.fs2_16.drop 3).all (screen keys246 2 4 6) = true := by decide +kernel
theorem group246_16 : Binary73.F2E2.fs2_16.all (screen keys246 2 4 6) = true :=
  four keys246 2 4 6 Binary73.F2E2.fs2_16 group246_16_0 group246_16_1 group246_16_2 group246_16_3
theorem group246_17_0 : (Binary73.F2E2.fs2_17.take 1).all (screen keys246 2 4 6) = true := by decide +kernel
theorem group246_17_1 : ((Binary73.F2E2.fs2_17.drop 1).take 1).all (screen keys246 2 4 6) = true := by decide +kernel
theorem group246_17_2 : ((Binary73.F2E2.fs2_17.drop 2).take 1).all (screen keys246 2 4 6) = true := by decide +kernel
theorem group246_17_3 : (Binary73.F2E2.fs2_17.drop 3).all (screen keys246 2 4 6) = true := by decide +kernel
theorem group246_17 : Binary73.F2E2.fs2_17.all (screen keys246 2 4 6) = true :=
  four keys246 2 4 6 Binary73.F2E2.fs2_17 group246_17_0 group246_17_1 group246_17_2 group246_17_3

#check group246_15_0
#check group246_15_1
#check group246_15_2
#check group246_15_3
#check group246_15
#check group246_16_0
#check group246_16_1
#check group246_16_2
#check group246_16_3
#check group246_16
#check group246_17_0
#check group246_17_1
#check group246_17_2
#check group246_17_3
#check group246_17
#print axioms group246_15_0
#print axioms group246_15_1
#print axioms group246_15_2
#print axioms group246_15_3
#print axioms group246_15
#print axioms group246_16_0
#print axioms group246_16_1
#print axioms group246_16_2
#print axioms group246_16_3
#print axioms group246_16
#print axioms group246_17_0
#print axioms group246_17_1
#print axioms group246_17_2
#print axioms group246_17_3
#print axioms group246_17

end Binary73.F2E4
