import Binary73.F1Check113
import Binary73.F1Tables113

namespace Binary73.F1E7
set_option maxHeartbeats 26000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

/-- fList 0, positions 166 through 169 (zero based). -/
theorem group43 : fs43.all (screen 0) = true := by decide +kernel

/-- fList 0, positions 170 through 173 (zero based). -/
theorem group44 : fs44.all (screen 0) = true := by decide +kernel

/-- fList 0, positions 174 through 177 (zero based). -/
theorem group45 : fs45.all (screen 0) = true := by decide +kernel

/-- fList 0, positions 178 through 181 (zero based). -/
theorem group46 : fs46.all (screen 0) = true := by decide +kernel

/-- fList 0, positions 182 through 185 (zero based). -/
theorem group47 : fs47.all (screen 0) = true := by decide +kernel

#check Binary73.F1E7.group43
#check Binary73.F1E7.group44
#check Binary73.F1E7.group45
#check Binary73.F1E7.group46
#check Binary73.F1E7.group47

#print axioms Binary73.F1E7.group43
#print axioms Binary73.F1E7.group44
#print axioms Binary73.F1E7.group45
#print axioms Binary73.F1E7.group46
#print axioms Binary73.F1E7.group47

end Binary73.F1E7
