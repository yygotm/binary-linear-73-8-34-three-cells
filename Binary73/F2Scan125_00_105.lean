import Binary73.F2Check105
import Binary73.F2Tables101
import Binary73.F2Keys125_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem group125_2 : Binary73.F2E2.fs1_2.all (screen keys125 1 2 5) = true := by decide +kernel
theorem group125_3 : Binary73.F2E2.fs1_3.all (screen keys125 1 2 5) = true := by decide +kernel
theorem group125_4 : Binary73.F2E2.fs1_4.all (screen keys125 1 2 5) = true := by decide +kernel
theorem group125_5 : Binary73.F2E2.fs1_5.all (screen keys125 1 2 5) = true := by decide +kernel
theorem group125_6 : Binary73.F2E2.fs1_6.all (screen keys125 1 2 5) = true := by decide +kernel
theorem group125_9 : Binary73.F2E2.fs1_9.all (screen keys125 1 2 5) = true := by decide +kernel
theorem group125_10 : Binary73.F2E2.fs1_10.all (screen keys125 1 2 5) = true := by decide +kernel

#check group125_2
#check group125_3
#check group125_4
#check group125_5
#check group125_6
#check group125_9
#check group125_10
#print axioms group125_2
#print axioms group125_3
#print axioms group125_4
#print axioms group125_5
#print axioms group125_6
#print axioms group125_9
#print axioms group125_10

end Binary73.F2E4
