import Binary73.F2Check105
import Binary73.F2Tables101
import Binary73.F2Keys215_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem group215_15_0 : (Binary73.F2E2.fs2_15.take 1).all (screen keys215 2 1 5) = true := by decide +kernel
theorem group215_15_1 : ((Binary73.F2E2.fs2_15.drop 1).take 1).all (screen keys215 2 1 5) = true := by decide +kernel
theorem group215_15_2 : ((Binary73.F2E2.fs2_15.drop 2).take 1).all (screen keys215 2 1 5) = true := by decide +kernel
theorem group215_15_3 : (Binary73.F2E2.fs2_15.drop 3).all (screen keys215 2 1 5) = true := by decide +kernel
theorem group215_15 : Binary73.F2E2.fs2_15.all (screen keys215 2 1 5) = true :=
  four keys215 2 1 5 Binary73.F2E2.fs2_15 group215_15_0 group215_15_1 group215_15_2 group215_15_3
theorem group215_16_0 : (Binary73.F2E2.fs2_16.take 1).all (screen keys215 2 1 5) = true := by decide +kernel
theorem group215_16_1 : ((Binary73.F2E2.fs2_16.drop 1).take 1).all (screen keys215 2 1 5) = true := by decide +kernel
theorem group215_16_2 : ((Binary73.F2E2.fs2_16.drop 2).take 1).all (screen keys215 2 1 5) = true := by decide +kernel
theorem group215_16_3 : (Binary73.F2E2.fs2_16.drop 3).all (screen keys215 2 1 5) = true := by decide +kernel
theorem group215_16 : Binary73.F2E2.fs2_16.all (screen keys215 2 1 5) = true :=
  four keys215 2 1 5 Binary73.F2E2.fs2_16 group215_16_0 group215_16_1 group215_16_2 group215_16_3
theorem group215_17_0 : (Binary73.F2E2.fs2_17.take 1).all (screen keys215 2 1 5) = true := by decide +kernel
theorem group215_17_1 : ((Binary73.F2E2.fs2_17.drop 1).take 1).all (screen keys215 2 1 5) = true := by decide +kernel
theorem group215_17_2 : ((Binary73.F2E2.fs2_17.drop 2).take 1).all (screen keys215 2 1 5) = true := by decide +kernel
theorem group215_17_3 : (Binary73.F2E2.fs2_17.drop 3).all (screen keys215 2 1 5) = true := by decide +kernel
theorem group215_17 : Binary73.F2E2.fs2_17.all (screen keys215 2 1 5) = true :=
  four keys215 2 1 5 Binary73.F2E2.fs2_17 group215_17_0 group215_17_1 group215_17_2 group215_17_3

#check group215_15_0
#check group215_15_1
#check group215_15_2
#check group215_15_3
#check group215_15
#check group215_16_0
#check group215_16_1
#check group215_16_2
#check group215_16_3
#check group215_16
#check group215_17_0
#check group215_17_1
#check group215_17_2
#check group215_17_3
#check group215_17
#print axioms group215_15_0
#print axioms group215_15_1
#print axioms group215_15_2
#print axioms group215_15_3
#print axioms group215_15
#print axioms group215_16_0
#print axioms group215_16_1
#print axioms group215_16_2
#print axioms group215_16_3
#print axioms group215_16
#print axioms group215_17_0
#print axioms group215_17_1
#print axioms group215_17_2
#print axioms group215_17_3
#print axioms group215_17

end Binary73.F2E4
