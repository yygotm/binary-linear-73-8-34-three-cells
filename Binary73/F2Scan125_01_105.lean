import Binary73.F2Check105
import Binary73.F2Tables101
import Binary73.F2Keys125_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem group125_11 : Binary73.F2E2.fs1_11.all (screen keys125 1 2 5) = true := by decide +kernel
theorem group125_12 : Binary73.F2E2.fs1_12.all (screen keys125 1 2 5) = true := by decide +kernel
theorem group125_13 : Binary73.F2E2.fs1_13.all (screen keys125 1 2 5) = true := by decide +kernel
theorem group125_14 : Binary73.F2E2.fs1_14.all (screen keys125 1 2 5) = true := by decide +kernel
theorem group125_17 : Binary73.F2E2.fs1_17.all (screen keys125 1 2 5) = true := by decide +kernel
theorem group125_20 : Binary73.F2E2.fs1_20.all (screen keys125 1 2 5) = true := by decide +kernel
theorem group125_21 : Binary73.F2E2.fs1_21.all (screen keys125 1 2 5) = true := by decide +kernel

#check group125_11
#check group125_12
#check group125_13
#check group125_14
#check group125_17
#check group125_20
#check group125_21
#print axioms group125_11
#print axioms group125_12
#print axioms group125_13
#print axioms group125_14
#print axioms group125_17
#print axioms group125_20
#print axioms group125_21

end Binary73.F2E4
