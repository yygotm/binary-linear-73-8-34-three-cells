import Binary73.F1Check113
import Binary73.F1Tables113

namespace Binary73.F1E7
set_option maxHeartbeats 26000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

/-- fList 0, positions 126 through 129 (zero based). -/
theorem group33 : fs33.all (screen 0) = true := by decide +kernel

/-- fList 0, positions 130 through 133 (zero based). -/
theorem group34 : fs34.all (screen 0) = true := by decide +kernel

/-- fList 0, positions 134 through 137 (zero based). -/
theorem group35 : fs35.all (screen 0) = true := by decide +kernel

/-- fList 0, positions 138 through 141 (zero based). -/
theorem group36 : fs36.all (screen 0) = true := by decide +kernel

/-- fList 0, positions 142 through 145 (zero based). -/
theorem group37 : fs37.all (screen 0) = true := by decide +kernel

#check Binary73.F1E7.group33
#check Binary73.F1E7.group34
#check Binary73.F1E7.group35
#check Binary73.F1E7.group36
#check Binary73.F1E7.group37

#print axioms Binary73.F1E7.group33
#print axioms Binary73.F1E7.group34
#print axioms Binary73.F1E7.group35
#print axioms Binary73.F1E7.group36
#print axioms Binary73.F1E7.group37

end Binary73.F1E7
