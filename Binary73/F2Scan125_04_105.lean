import Binary73.F2Check105
import Binary73.F2Tables101
import Binary73.F2Keys125_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem group125_18_0 : (Binary73.F2E2.fs1_18.take 1).all (screen keys125 1 2 5) = true := by decide +kernel
theorem group125_18_1 : ((Binary73.F2E2.fs1_18.drop 1).take 1).all (screen keys125 1 2 5) = true := by decide +kernel
theorem group125_18_2 : ((Binary73.F2E2.fs1_18.drop 2).take 1).all (screen keys125 1 2 5) = true := by decide +kernel
theorem group125_18_3 : (Binary73.F2E2.fs1_18.drop 3).all (screen keys125 1 2 5) = true := by decide +kernel
theorem group125_18 : Binary73.F2E2.fs1_18.all (screen keys125 1 2 5) = true :=
  four keys125 1 2 5 Binary73.F2E2.fs1_18 group125_18_0 group125_18_1 group125_18_2 group125_18_3
theorem group125_19_0 : (Binary73.F2E2.fs1_19.take 1).all (screen keys125 1 2 5) = true := by decide +kernel
theorem group125_19_1 : ((Binary73.F2E2.fs1_19.drop 1).take 1).all (screen keys125 1 2 5) = true := by decide +kernel
theorem group125_19_2 : ((Binary73.F2E2.fs1_19.drop 2).take 1).all (screen keys125 1 2 5) = true := by decide +kernel
theorem group125_19_3 : (Binary73.F2E2.fs1_19.drop 3).all (screen keys125 1 2 5) = true := by decide +kernel
theorem group125_19 : Binary73.F2E2.fs1_19.all (screen keys125 1 2 5) = true :=
  four keys125 1 2 5 Binary73.F2E2.fs1_19 group125_19_0 group125_19_1 group125_19_2 group125_19_3

#check group125_18_0
#check group125_18_1
#check group125_18_2
#check group125_18_3
#check group125_18
#check group125_19_0
#check group125_19_1
#check group125_19_2
#check group125_19_3
#check group125_19
#print axioms group125_18_0
#print axioms group125_18_1
#print axioms group125_18_2
#print axioms group125_18_3
#print axioms group125_18
#print axioms group125_19_0
#print axioms group125_19_1
#print axioms group125_19_2
#print axioms group125_19_3
#print axioms group125_19

end Binary73.F2E4
