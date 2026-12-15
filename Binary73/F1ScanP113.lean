import Binary73.F1Check113
import Binary73.F1Tables113

namespace Binary73.F1E7
set_option maxHeartbeats 26000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

/-- fList 0, positions 207 through 210 (zero based). -/
theorem group54 : fs54.all (screen 0) = true := by decide +kernel

/-- fList 0, positions 211 through 214 (zero based). -/
theorem group55 : fs55.all (screen 0) = true := by decide +kernel

/-- fList 0, positions 215 through 218 (zero based). -/
theorem group56 : fs56.all (screen 0) = true := by decide +kernel

/-- fList 0, positions 220 through 223 (zero based). -/
theorem group58 : fs58.all (screen 0) = true := by decide +kernel

/-- fList 0, positions 224 through 227 (zero based). -/
theorem group59 : fs59.all (screen 0) = true := by decide +kernel

#check Binary73.F1E7.group54
#check Binary73.F1E7.group55
#check Binary73.F1E7.group56
#check Binary73.F1E7.group58
#check Binary73.F1E7.group59

#print axioms Binary73.F1E7.group54
#print axioms Binary73.F1E7.group55
#print axioms Binary73.F1E7.group56
#print axioms Binary73.F1E7.group58
#print axioms Binary73.F1E7.group59

end Binary73.F1E7
