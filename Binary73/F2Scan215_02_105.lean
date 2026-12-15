import Binary73.F2Check105
import Binary73.F2Tables101
import Binary73.F2Keys215_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem group215_0_0 : (Binary73.F2E2.fs2_0.take 1).all (screen keys215 2 1 5) = true := by decide +kernel
theorem group215_0_1 : ((Binary73.F2E2.fs2_0.drop 1).take 1).all (screen keys215 2 1 5) = true := by decide +kernel
theorem group215_0_2 : ((Binary73.F2E2.fs2_0.drop 2).take 1).all (screen keys215 2 1 5) = true := by decide +kernel
theorem group215_0_3 : (Binary73.F2E2.fs2_0.drop 3).all (screen keys215 2 1 5) = true := by decide +kernel
theorem group215_0 : Binary73.F2E2.fs2_0.all (screen keys215 2 1 5) = true :=
  four keys215 2 1 5 Binary73.F2E2.fs2_0 group215_0_0 group215_0_1 group215_0_2 group215_0_3
theorem group215_2_0 : (Binary73.F2E2.fs2_2.take 1).all (screen keys215 2 1 5) = true := by decide +kernel
theorem group215_2_1 : ((Binary73.F2E2.fs2_2.drop 1).take 1).all (screen keys215 2 1 5) = true := by decide +kernel
theorem group215_2_2 : ((Binary73.F2E2.fs2_2.drop 2).take 1).all (screen keys215 2 1 5) = true := by decide +kernel
theorem group215_2_3 : (Binary73.F2E2.fs2_2.drop 3).all (screen keys215 2 1 5) = true := by decide +kernel
theorem group215_2 : Binary73.F2E2.fs2_2.all (screen keys215 2 1 5) = true :=
  four keys215 2 1 5 Binary73.F2E2.fs2_2 group215_2_0 group215_2_1 group215_2_2 group215_2_3
theorem group215_3_0 : (Binary73.F2E2.fs2_3.take 1).all (screen keys215 2 1 5) = true := by decide +kernel
theorem group215_3_1 : ((Binary73.F2E2.fs2_3.drop 1).take 1).all (screen keys215 2 1 5) = true := by decide +kernel
theorem group215_3_2 : ((Binary73.F2E2.fs2_3.drop 2).take 1).all (screen keys215 2 1 5) = true := by decide +kernel
theorem group215_3_3 : (Binary73.F2E2.fs2_3.drop 3).all (screen keys215 2 1 5) = true := by decide +kernel
theorem group215_3 : Binary73.F2E2.fs2_3.all (screen keys215 2 1 5) = true :=
  four keys215 2 1 5 Binary73.F2E2.fs2_3 group215_3_0 group215_3_1 group215_3_2 group215_3_3

#check group215_0_0
#check group215_0_1
#check group215_0_2
#check group215_0_3
#check group215_0
#check group215_2_0
#check group215_2_1
#check group215_2_2
#check group215_2_3
#check group215_2
#check group215_3_0
#check group215_3_1
#check group215_3_2
#check group215_3_3
#check group215_3
#print axioms group215_0_0
#print axioms group215_0_1
#print axioms group215_0_2
#print axioms group215_0_3
#print axioms group215_0
#print axioms group215_2_0
#print axioms group215_2_1
#print axioms group215_2_2
#print axioms group215_2_3
#print axioms group215_2
#print axioms group215_3_0
#print axioms group215_3_1
#print axioms group215_3_2
#print axioms group215_3_3
#print axioms group215_3

end Binary73.F2E4
