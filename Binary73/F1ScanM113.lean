import Binary73.F1Check113
import Binary73.F1Tables113

namespace Binary73.F1E7
set_option maxHeartbeats 26000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

/-- fList 0, positions 146 through 149 (zero based). -/
theorem group38 : fs38.all (screen 0) = true := by decide +kernel

/-- fList 0, positions 150 through 153 (zero based). -/
theorem group39 : fs39.all (screen 0) = true := by decide +kernel

/-- fList 0, positions 154 through 157 (zero based). -/
theorem group40 : fs40.all (screen 0) = true := by decide +kernel

/-- fList 0, positions 158 through 161 (zero based). -/
theorem group41 : fs41.all (screen 0) = true := by decide +kernel

/-- fList 0, positions 162 through 165 (zero based). -/
theorem group42 : fs42.all (screen 0) = true := by decide +kernel

#check Binary73.F1E7.group38
#check Binary73.F1E7.group39
#check Binary73.F1E7.group40
#check Binary73.F1E7.group41
#check Binary73.F1E7.group42

#print axioms Binary73.F1E7.group38
#print axioms Binary73.F1E7.group39
#print axioms Binary73.F1E7.group40
#print axioms Binary73.F1E7.group41
#print axioms Binary73.F1E7.group42

end Binary73.F1E7
