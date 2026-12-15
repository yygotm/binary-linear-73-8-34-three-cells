import Binary73.F1Check113
import Binary73.F1Tables113

namespace Binary73.F1E7
set_option maxHeartbeats 26000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

/-- fList 0, positions 25 through 28 (zero based). -/
theorem group7 : fs7.all (screen 0) = true := by decide +kernel

/-- fList 0, positions 29 through 32 (zero based). -/
theorem group8 : fs8.all (screen 0) = true := by decide +kernel

/-- fList 0, positions 33 through 36 (zero based). -/
theorem group9 : fs9.all (screen 0) = true := by decide +kernel

/-- fList 0, positions 37 through 40 (zero based). -/
theorem group10 : fs10.all (screen 0) = true := by decide +kernel

/-- fList 0, positions 41 through 44 (zero based). -/
theorem group11 : fs11.all (screen 0) = true := by decide +kernel

#check Binary73.F1E7.group7
#check Binary73.F1E7.group8
#check Binary73.F1E7.group9
#check Binary73.F1E7.group10
#check Binary73.F1E7.group11

#print axioms Binary73.F1E7.group7
#print axioms Binary73.F1E7.group8
#print axioms Binary73.F1E7.group9
#print axioms Binary73.F1E7.group10
#print axioms Binary73.F1E7.group11

end Binary73.F1E7
