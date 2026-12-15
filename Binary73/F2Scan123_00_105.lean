import Binary73.F2Check105
import Binary73.F2Tables101
import Binary73.F2Keys123_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem group123_20 : Binary73.F2E2.fs1_20.all (screen keys123 1 2 3) = true := by decide +kernel

#check group123_20
#print axioms group123_20

end Binary73.F2E4
