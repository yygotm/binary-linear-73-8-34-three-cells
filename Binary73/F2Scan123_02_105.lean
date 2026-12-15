import Binary73.F2Check105
import Binary73.F2Tables101
import Binary73.F2Keys123_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem group123_11 : Binary73.F2E2.fs1_11.all (screen keys123 1 2 3) = true := by decide +kernel
theorem group123_12 : Binary73.F2E2.fs1_12.all (screen keys123 1 2 3) = true := by decide +kernel
theorem group123_13 : Binary73.F2E2.fs1_13.all (screen keys123 1 2 3) = true := by decide +kernel
theorem group123_14 : Binary73.F2E2.fs1_14.all (screen keys123 1 2 3) = true := by decide +kernel
theorem group123_17 : Binary73.F2E2.fs1_17.all (screen keys123 1 2 3) = true := by decide +kernel
theorem group123_21 : Binary73.F2E2.fs1_21.all (screen keys123 1 2 3) = true := by decide +kernel

#check group123_11
#check group123_12
#check group123_13
#check group123_14
#check group123_17
#check group123_21
#print axioms group123_11
#print axioms group123_12
#print axioms group123_13
#print axioms group123_14
#print axioms group123_17
#print axioms group123_21

end Binary73.F2E4
