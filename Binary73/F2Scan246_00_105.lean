import Binary73.F2Check105
import Binary73.F2Tables101
import Binary73.F2Keys246_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem group246_1 : Binary73.F2E2.fs2_1.all (screen keys246 2 4 6) = true := by decide +kernel
theorem group246_5 : Binary73.F2E2.fs2_5.all (screen keys246 2 4 6) = true := by decide +kernel
theorem group246_6 : Binary73.F2E2.fs2_6.all (screen keys246 2 4 6) = true := by decide +kernel
theorem group246_7 : Binary73.F2E2.fs2_7.all (screen keys246 2 4 6) = true := by decide +kernel
theorem group246_8 : Binary73.F2E2.fs2_8.all (screen keys246 2 4 6) = true := by decide +kernel
theorem group246_9 : Binary73.F2E2.fs2_9.all (screen keys246 2 4 6) = true := by decide +kernel
theorem group246_10 : Binary73.F2E2.fs2_10.all (screen keys246 2 4 6) = true := by decide +kernel

#check group246_1
#check group246_5
#check group246_6
#check group246_7
#check group246_8
#check group246_9
#check group246_10
#print axioms group246_1
#print axioms group246_5
#print axioms group246_6
#print axioms group246_7
#print axioms group246_8
#print axioms group246_9
#print axioms group246_10

end Binary73.F2E4
