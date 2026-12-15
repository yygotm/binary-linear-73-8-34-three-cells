import Binary73.F1Check113
import Binary73.F1Tables113

namespace Binary73.F1E7
set_option maxHeartbeats 26000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

/-- fList 0, positions 187 through 190 (zero based). -/
theorem group49 : fs49.all (screen 0) = true := by decide +kernel

/-- fList 0, positions 191 through 194 (zero based). -/
theorem group50 : fs50.all (screen 0) = true := by decide +kernel

/-- fList 0, positions 195 through 198 (zero based). -/
theorem group51 : fs51.all (screen 0) = true := by decide +kernel

/-- fList 0, positions 199 through 202 (zero based). -/
theorem group52 : fs52.all (screen 0) = true := by decide +kernel

/-- fList 0, positions 203 through 206 (zero based). -/
theorem group53 : fs53.all (screen 0) = true := by decide +kernel

#check Binary73.F1E7.group49
#check Binary73.F1E7.group50
#check Binary73.F1E7.group51
#check Binary73.F1E7.group52
#check Binary73.F1E7.group53

#print axioms Binary73.F1E7.group49
#print axioms Binary73.F1E7.group50
#print axioms Binary73.F1E7.group51
#print axioms Binary73.F1E7.group52
#print axioms Binary73.F1E7.group53

end Binary73.F1E7
