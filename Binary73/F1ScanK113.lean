import Binary73.F1Check113
import Binary73.F1Tables113

namespace Binary73.F1E7
set_option maxHeartbeats 26000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

/-- fList 0, positions 106 through 109 (zero based). -/
theorem group28 : fs28.all (screen 0) = true := by decide +kernel

/-- fList 0, positions 110 through 113 (zero based). -/
theorem group29 : fs29.all (screen 0) = true := by decide +kernel

/-- fList 0, positions 114 through 117 (zero based). -/
theorem group30 : fs30.all (screen 0) = true := by decide +kernel

/-- fList 0, positions 118 through 121 (zero based). -/
theorem group31 : fs31.all (screen 0) = true := by decide +kernel

/-- fList 0, positions 122 through 125 (zero based). -/
theorem group32 : fs32.all (screen 0) = true := by decide +kernel

#check Binary73.F1E7.group28
#check Binary73.F1E7.group29
#check Binary73.F1E7.group30
#check Binary73.F1E7.group31
#check Binary73.F1E7.group32

#print axioms Binary73.F1E7.group28
#print axioms Binary73.F1E7.group29
#print axioms Binary73.F1E7.group30
#print axioms Binary73.F1E7.group31
#print axioms Binary73.F1E7.group32

end Binary73.F1E7
