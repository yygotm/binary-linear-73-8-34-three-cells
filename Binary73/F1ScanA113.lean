import Binary73.F1Check113
import Binary73.F1Tables113

namespace Binary73.F1E7
set_option maxHeartbeats 26000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

/-- fList 0, positions 1 through 4 (zero based). -/
theorem group1 : fs1.all (screen 0) = true := by decide +kernel

#check Binary73.F1E7.group1

#print axioms Binary73.F1E7.group1

end Binary73.F1E7
