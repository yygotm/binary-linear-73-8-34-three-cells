import Binary73.F2Check105
import Binary73.F2Tables101
import Binary73.F2Keys246_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem group246_4_0 : (Binary73.F2E2.fs2_4.take 1).all (screen keys246 2 4 6) = true := by decide +kernel
theorem group246_4_1 : ((Binary73.F2E2.fs2_4.drop 1).take 1).all (screen keys246 2 4 6) = true := by decide +kernel
theorem group246_4_2 : ((Binary73.F2E2.fs2_4.drop 2).take 1).all (screen keys246 2 4 6) = true := by decide +kernel
theorem group246_4_3 : (Binary73.F2E2.fs2_4.drop 3).all (screen keys246 2 4 6) = true := by decide +kernel
theorem group246_4 : Binary73.F2E2.fs2_4.all (screen keys246 2 4 6) = true :=
  four keys246 2 4 6 Binary73.F2E2.fs2_4 group246_4_0 group246_4_1 group246_4_2 group246_4_3
theorem group246_13_0 : (Binary73.F2E2.fs2_13.take 1).all (screen keys246 2 4 6) = true := by decide +kernel
theorem group246_13_1 : ((Binary73.F2E2.fs2_13.drop 1).take 1).all (screen keys246 2 4 6) = true := by decide +kernel
theorem group246_13_2 : ((Binary73.F2E2.fs2_13.drop 2).take 1).all (screen keys246 2 4 6) = true := by decide +kernel
theorem group246_13_3 : (Binary73.F2E2.fs2_13.drop 3).all (screen keys246 2 4 6) = true := by decide +kernel
theorem group246_13 : Binary73.F2E2.fs2_13.all (screen keys246 2 4 6) = true :=
  four keys246 2 4 6 Binary73.F2E2.fs2_13 group246_13_0 group246_13_1 group246_13_2 group246_13_3
theorem group246_14_0 : (Binary73.F2E2.fs2_14.take 1).all (screen keys246 2 4 6) = true := by decide +kernel
theorem group246_14_1 : ((Binary73.F2E2.fs2_14.drop 1).take 1).all (screen keys246 2 4 6) = true := by decide +kernel
theorem group246_14_2 : ((Binary73.F2E2.fs2_14.drop 2).take 1).all (screen keys246 2 4 6) = true := by decide +kernel
theorem group246_14_3 : (Binary73.F2E2.fs2_14.drop 3).all (screen keys246 2 4 6) = true := by decide +kernel
theorem group246_14 : Binary73.F2E2.fs2_14.all (screen keys246 2 4 6) = true :=
  four keys246 2 4 6 Binary73.F2E2.fs2_14 group246_14_0 group246_14_1 group246_14_2 group246_14_3

#check group246_4_0
#check group246_4_1
#check group246_4_2
#check group246_4_3
#check group246_4
#check group246_13_0
#check group246_13_1
#check group246_13_2
#check group246_13_3
#check group246_13
#check group246_14_0
#check group246_14_1
#check group246_14_2
#check group246_14_3
#check group246_14
#print axioms group246_4_0
#print axioms group246_4_1
#print axioms group246_4_2
#print axioms group246_4_3
#print axioms group246_4
#print axioms group246_13_0
#print axioms group246_13_1
#print axioms group246_13_2
#print axioms group246_13_3
#print axioms group246_13
#print axioms group246_14_0
#print axioms group246_14_1
#print axioms group246_14_2
#print axioms group246_14_3
#print axioms group246_14

end Binary73.F2E4
