import Binary73.F2Check105
import Binary73.F2Tables101
import Binary73.F2Keys215_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem group215_1 : Binary73.F2E2.fs2_1.all (screen keys215 2 1 5) = true := by decide +kernel
theorem group215_5 : Binary73.F2E2.fs2_5.all (screen keys215 2 1 5) = true := by decide +kernel
theorem group215_6 : Binary73.F2E2.fs2_6.all (screen keys215 2 1 5) = true := by decide +kernel
theorem group215_7 : Binary73.F2E2.fs2_7.all (screen keys215 2 1 5) = true := by decide +kernel
theorem group215_8 : Binary73.F2E2.fs2_8.all (screen keys215 2 1 5) = true := by decide +kernel
theorem group215_9 : Binary73.F2E2.fs2_9.all (screen keys215 2 1 5) = true := by decide +kernel
theorem group215_10 : Binary73.F2E2.fs2_10.all (screen keys215 2 1 5) = true := by decide +kernel

#check group215_1
#check group215_5
#check group215_6
#check group215_7
#check group215_8
#check group215_9
#check group215_10
#print axioms group215_1
#print axioms group215_5
#print axioms group215_6
#print axioms group215_7
#print axioms group215_8
#print axioms group215_9
#print axioms group215_10

end Binary73.F2E4
