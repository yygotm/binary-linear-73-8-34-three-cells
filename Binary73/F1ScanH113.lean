import Binary73.F1Check113
import Binary73.F1Tables113

namespace Binary73.F1E7
set_option maxHeartbeats 26000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

/-- fList 0, positions 45 through 48 (zero based). -/
theorem group12 : fs12.all (screen 0) = true := by decide +kernel

/-- fList 0, positions 50 through 53 (zero based). -/
theorem group14 : fs14.all (screen 0) = true := by decide +kernel

/-- fList 0, positions 54 through 57 (zero based). -/
theorem group15 : fs15.all (screen 0) = true := by decide +kernel

/-- fList 0, positions 58 through 61 (zero based). -/
theorem group16 : fs16.all (screen 0) = true := by decide +kernel

/-- fList 0, positions 62 through 65 (zero based). -/
theorem group17 : fs17.all (screen 0) = true := by decide +kernel

#check Binary73.F1E7.group12
#check Binary73.F1E7.group14
#check Binary73.F1E7.group15
#check Binary73.F1E7.group16
#check Binary73.F1E7.group17

#print axioms Binary73.F1E7.group12
#print axioms Binary73.F1E7.group14
#print axioms Binary73.F1E7.group15
#print axioms Binary73.F1E7.group16
#print axioms Binary73.F1E7.group17

end Binary73.F1E7
