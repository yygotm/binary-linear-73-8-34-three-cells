import Binary73.F2Check105
import Binary73.F2Tables101
import Binary73.F2Keys215_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem group215_4_0 : (Binary73.F2E2.fs2_4.take 1).all (screen keys215 2 1 5) = true := by decide +kernel
theorem group215_4_1 : ((Binary73.F2E2.fs2_4.drop 1).take 1).all (screen keys215 2 1 5) = true := by decide +kernel
theorem group215_4_2 : ((Binary73.F2E2.fs2_4.drop 2).take 1).all (screen keys215 2 1 5) = true := by decide +kernel
theorem group215_4_3 : (Binary73.F2E2.fs2_4.drop 3).all (screen keys215 2 1 5) = true := by decide +kernel
theorem group215_4 : Binary73.F2E2.fs2_4.all (screen keys215 2 1 5) = true :=
  four keys215 2 1 5 Binary73.F2E2.fs2_4 group215_4_0 group215_4_1 group215_4_2 group215_4_3
theorem group215_13_0 : (Binary73.F2E2.fs2_13.take 1).all (screen keys215 2 1 5) = true := by decide +kernel
theorem group215_13_1 : ((Binary73.F2E2.fs2_13.drop 1).take 1).all (screen keys215 2 1 5) = true := by decide +kernel
theorem group215_13_2 : ((Binary73.F2E2.fs2_13.drop 2).take 1).all (screen keys215 2 1 5) = true := by decide +kernel
theorem group215_13_3 : (Binary73.F2E2.fs2_13.drop 3).all (screen keys215 2 1 5) = true := by decide +kernel
theorem group215_13 : Binary73.F2E2.fs2_13.all (screen keys215 2 1 5) = true :=
  four keys215 2 1 5 Binary73.F2E2.fs2_13 group215_13_0 group215_13_1 group215_13_2 group215_13_3
theorem group215_14_0 : (Binary73.F2E2.fs2_14.take 1).all (screen keys215 2 1 5) = true := by decide +kernel
theorem group215_14_1 : ((Binary73.F2E2.fs2_14.drop 1).take 1).all (screen keys215 2 1 5) = true := by decide +kernel
theorem group215_14_2 : ((Binary73.F2E2.fs2_14.drop 2).take 1).all (screen keys215 2 1 5) = true := by decide +kernel
theorem group215_14_3 : (Binary73.F2E2.fs2_14.drop 3).all (screen keys215 2 1 5) = true := by decide +kernel
theorem group215_14 : Binary73.F2E2.fs2_14.all (screen keys215 2 1 5) = true :=
  four keys215 2 1 5 Binary73.F2E2.fs2_14 group215_14_0 group215_14_1 group215_14_2 group215_14_3

#check group215_4_0
#check group215_4_1
#check group215_4_2
#check group215_4_3
#check group215_4
#check group215_13_0
#check group215_13_1
#check group215_13_2
#check group215_13_3
#check group215_13
#check group215_14_0
#check group215_14_1
#check group215_14_2
#check group215_14_3
#check group215_14
#print axioms group215_4_0
#print axioms group215_4_1
#print axioms group215_4_2
#print axioms group215_4_3
#print axioms group215_4
#print axioms group215_13_0
#print axioms group215_13_1
#print axioms group215_13_2
#print axioms group215_13_3
#print axioms group215_13
#print axioms group215_14_0
#print axioms group215_14_1
#print axioms group215_14_2
#print axioms group215_14_3
#print axioms group215_14

end Binary73.F2E4
