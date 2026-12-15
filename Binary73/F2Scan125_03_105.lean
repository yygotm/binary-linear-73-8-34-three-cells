import Binary73.F2Check105
import Binary73.F2Tables101
import Binary73.F2Keys125_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem group125_8_0 : (Binary73.F2E2.fs1_8.take 1).all (screen keys125 1 2 5) = true := by decide +kernel
theorem group125_8_1 : ((Binary73.F2E2.fs1_8.drop 1).take 1).all (screen keys125 1 2 5) = true := by decide +kernel
theorem group125_8_2 : ((Binary73.F2E2.fs1_8.drop 2).take 1).all (screen keys125 1 2 5) = true := by decide +kernel
theorem group125_8_3 : (Binary73.F2E2.fs1_8.drop 3).all (screen keys125 1 2 5) = true := by decide +kernel
theorem group125_8 : Binary73.F2E2.fs1_8.all (screen keys125 1 2 5) = true :=
  four keys125 1 2 5 Binary73.F2E2.fs1_8 group125_8_0 group125_8_1 group125_8_2 group125_8_3
theorem group125_15_0 : (Binary73.F2E2.fs1_15.take 1).all (screen keys125 1 2 5) = true := by decide +kernel
theorem group125_15_1 : ((Binary73.F2E2.fs1_15.drop 1).take 1).all (screen keys125 1 2 5) = true := by decide +kernel
theorem group125_15_2 : ((Binary73.F2E2.fs1_15.drop 2).take 1).all (screen keys125 1 2 5) = true := by decide +kernel
theorem group125_15_3 : (Binary73.F2E2.fs1_15.drop 3).all (screen keys125 1 2 5) = true := by decide +kernel
theorem group125_15 : Binary73.F2E2.fs1_15.all (screen keys125 1 2 5) = true :=
  four keys125 1 2 5 Binary73.F2E2.fs1_15 group125_15_0 group125_15_1 group125_15_2 group125_15_3
theorem group125_16_0 : (Binary73.F2E2.fs1_16.take 1).all (screen keys125 1 2 5) = true := by decide +kernel
theorem group125_16_1 : ((Binary73.F2E2.fs1_16.drop 1).take 1).all (screen keys125 1 2 5) = true := by decide +kernel
theorem group125_16_2 : ((Binary73.F2E2.fs1_16.drop 2).take 1).all (screen keys125 1 2 5) = true := by decide +kernel
theorem group125_16_3 : (Binary73.F2E2.fs1_16.drop 3).all (screen keys125 1 2 5) = true := by decide +kernel
theorem group125_16 : Binary73.F2E2.fs1_16.all (screen keys125 1 2 5) = true :=
  four keys125 1 2 5 Binary73.F2E2.fs1_16 group125_16_0 group125_16_1 group125_16_2 group125_16_3

#check group125_8_0
#check group125_8_1
#check group125_8_2
#check group125_8_3
#check group125_8
#check group125_15_0
#check group125_15_1
#check group125_15_2
#check group125_15_3
#check group125_15
#check group125_16_0
#check group125_16_1
#check group125_16_2
#check group125_16_3
#check group125_16
#print axioms group125_8_0
#print axioms group125_8_1
#print axioms group125_8_2
#print axioms group125_8_3
#print axioms group125_8
#print axioms group125_15_0
#print axioms group125_15_1
#print axioms group125_15_2
#print axioms group125_15_3
#print axioms group125_15
#print axioms group125_16_0
#print axioms group125_16_1
#print axioms group125_16_2
#print axioms group125_16_3
#print axioms group125_16

end Binary73.F2E4
