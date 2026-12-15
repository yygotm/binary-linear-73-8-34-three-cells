import Binary73.F1Check113
import Binary73.F1Tables113

namespace Binary73.F1E7
set_option maxHeartbeats 26000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

/-- fList 0, positions 5 through 8 (zero based). -/
theorem group2 : fs2.all (screen 0) = true := by decide +kernel

/-- fList 0, positions 9 through 12 (zero based). -/
theorem group3 : fs3.all (screen 0) = true := by decide +kernel

/-- fList 0, positions 13 through 16 (zero based). -/
theorem group4 : fs4.all (screen 0) = true := by decide +kernel

/-- fList 0, positions 17 through 20 (zero based). -/
theorem group5 : fs5.all (screen 0) = true := by decide +kernel

/-- fList 0, positions 21 through 24 (zero based). -/
theorem group6 : fs6.all (screen 0) = true := by decide +kernel

#check Binary73.F1E7.group2
#check Binary73.F1E7.group3
#check Binary73.F1E7.group4
#check Binary73.F1E7.group5
#check Binary73.F1E7.group6

#print axioms Binary73.F1E7.group2
#print axioms Binary73.F1E7.group3
#print axioms Binary73.F1E7.group4
#print axioms Binary73.F1E7.group5
#print axioms Binary73.F1E7.group6

end Binary73.F1E7
