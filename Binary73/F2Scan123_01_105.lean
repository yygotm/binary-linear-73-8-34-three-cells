import Binary73.F2Check105
import Binary73.F2Tables101
import Binary73.F2Keys123_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem group123_2 : Binary73.F2E2.fs1_2.all (screen keys123 1 2 3) = true := by decide +kernel
theorem group123_3 : Binary73.F2E2.fs1_3.all (screen keys123 1 2 3) = true := by decide +kernel
theorem group123_4 : Binary73.F2E2.fs1_4.all (screen keys123 1 2 3) = true := by decide +kernel
theorem group123_5 : Binary73.F2E2.fs1_5.all (screen keys123 1 2 3) = true := by decide +kernel
theorem group123_6 : Binary73.F2E2.fs1_6.all (screen keys123 1 2 3) = true := by decide +kernel
theorem group123_9 : Binary73.F2E2.fs1_9.all (screen keys123 1 2 3) = true := by decide +kernel
theorem group123_10 : Binary73.F2E2.fs1_10.all (screen keys123 1 2 3) = true := by decide +kernel

#check group123_2
#check group123_3
#check group123_4
#check group123_5
#check group123_6
#check group123_9
#check group123_10
#print axioms group123_2
#print axioms group123_3
#print axioms group123_4
#print axioms group123_5
#print axioms group123_6
#print axioms group123_9
#print axioms group123_10

end Binary73.F2E4
