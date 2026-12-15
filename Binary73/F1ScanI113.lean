import Binary73.F1Check113
import Binary73.F1Tables113

namespace Binary73.F1E7
set_option maxHeartbeats 26000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

/-- fList 0, positions 66 through 69 (zero based). -/
theorem group18 : fs18.all (screen 0) = true := by decide +kernel

/-- fList 0, positions 70 through 73 (zero based). -/
theorem group19 : fs19.all (screen 0) = true := by decide +kernel

/-- fList 0, positions 74 through 77 (zero based). -/
theorem group20 : fs20.all (screen 0) = true := by decide +kernel

/-- fList 0, positions 78 through 81 (zero based). -/
theorem group21 : fs21.all (screen 0) = true := by decide +kernel

/-- fList 0, positions 82 through 85 (zero based). -/
theorem group22 : fs22.all (screen 0) = true := by decide +kernel

#check Binary73.F1E7.group18
#check Binary73.F1E7.group19
#check Binary73.F1E7.group20
#check Binary73.F1E7.group21
#check Binary73.F1E7.group22

#print axioms Binary73.F1E7.group18
#print axioms Binary73.F1E7.group19
#print axioms Binary73.F1E7.group20
#print axioms Binary73.F1E7.group21
#print axioms Binary73.F1E7.group22

end Binary73.F1E7
