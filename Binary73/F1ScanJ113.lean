import Binary73.F1Check113
import Binary73.F1Tables113

namespace Binary73.F1E7
set_option maxHeartbeats 26000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

/-- fList 0, positions 86 through 89 (zero based). -/
theorem group23 : fs23.all (screen 0) = true := by decide +kernel

/-- fList 0, positions 90 through 93 (zero based). -/
theorem group24 : fs24.all (screen 0) = true := by decide +kernel

/-- fList 0, positions 94 through 97 (zero based). -/
theorem group25 : fs25.all (screen 0) = true := by decide +kernel

/-- fList 0, positions 98 through 101 (zero based). -/
theorem group26 : fs26.all (screen 0) = true := by decide +kernel

/-- fList 0, positions 102 through 105 (zero based). -/
theorem group27 : fs27.all (screen 0) = true := by decide +kernel

#check Binary73.F1E7.group23
#check Binary73.F1E7.group24
#check Binary73.F1E7.group25
#check Binary73.F1E7.group26
#check Binary73.F1E7.group27

#print axioms Binary73.F1E7.group23
#print axioms Binary73.F1E7.group24
#print axioms Binary73.F1E7.group25
#print axioms Binary73.F1E7.group26
#print axioms Binary73.F1E7.group27

end Binary73.F1E7
