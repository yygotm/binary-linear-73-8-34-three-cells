import Binary73.F1Check115
import Binary73.F1ETable115
import Binary73.F1Tables113
import Binary73.F1TableA115
import Binary73.F1TableB115
import Binary73.F1TableC115
import Binary73.F1TableD115
import Binary73.F1TableE115

namespace Binary73.F1E4
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem scan54_123 : groupOK es123 Binary73.F1E7.fs54 = true := by decide +kernel
theorem scan54_124 : groupOK es124 Binary73.F1E7.fs54 = true := by decide +kernel
theorem scan54_125 : groupOK es125 Binary73.F1E7.fs54 = true := by decide +kernel
theorem scan54_135 : groupOK es135 Binary73.F1E7.fs54 = true := by decide +kernel
theorem scan54_246 : groupOK es246 Binary73.F1E7.fs54 = true := by decide +kernel

theorem group54 : groupOK blocks.flatten Binary73.F1E7.fs54 = true :=
  join_blocks Binary73.F1E7.fs54 scan54_123 scan54_124 scan54_125 scan54_135 scan54_246

theorem scan55_123 : groupOK es123 Binary73.F1E7.fs55 = true := by decide +kernel
theorem scan55_124 : groupOK es124 Binary73.F1E7.fs55 = true := by decide +kernel
theorem scan55_125 : groupOK es125 Binary73.F1E7.fs55 = true := by decide +kernel
theorem scan55_135 : groupOK es135 Binary73.F1E7.fs55 = true := by decide +kernel
theorem scan55_246 : groupOK es246 Binary73.F1E7.fs55 = true := by decide +kernel

theorem group55 : groupOK blocks.flatten Binary73.F1E7.fs55 = true :=
  join_blocks Binary73.F1E7.fs55 scan55_123 scan55_124 scan55_125 scan55_135 scan55_246

theorem scan56_123 : groupOK es123 Binary73.F1E7.fs56 = true := by decide +kernel
theorem scan56_124 : groupOK es124 Binary73.F1E7.fs56 = true := by decide +kernel
theorem scan56_125 : groupOK es125 Binary73.F1E7.fs56 = true := by decide +kernel
theorem scan56_135 : groupOK es135 Binary73.F1E7.fs56 = true := by decide +kernel
theorem scan56_246 : groupOK es246 Binary73.F1E7.fs56 = true := by decide +kernel

theorem group56 : groupOK blocks.flatten Binary73.F1E7.fs56 = true :=
  join_blocks Binary73.F1E7.fs56 scan56_123 scan56_124 scan56_125 scan56_135 scan56_246

theorem scan57_123 : groupOK es123 Binary73.F1E7.fs57 = true := by decide +kernel
theorem scan57_124 : groupOK es124 Binary73.F1E7.fs57 = true := by decide +kernel
theorem scan57_125 : groupOK es125 Binary73.F1E7.fs57 = true := by decide +kernel
theorem scan57_135 : groupOK es135 Binary73.F1E7.fs57 = true := by decide +kernel
theorem scan57_246 : groupOK es246 Binary73.F1E7.fs57 = true := by decide +kernel

theorem group57 : groupOK blocks.flatten Binary73.F1E7.fs57 = true :=
  join_blocks Binary73.F1E7.fs57 scan57_123 scan57_124 scan57_125 scan57_135 scan57_246

#check Binary73.F1E4.scan54_123
#check Binary73.F1E4.scan54_124
#check Binary73.F1E4.scan54_125
#check Binary73.F1E4.scan54_135
#check Binary73.F1E4.scan54_246
#check Binary73.F1E4.group54
#check Binary73.F1E4.scan55_123
#check Binary73.F1E4.scan55_124
#check Binary73.F1E4.scan55_125
#check Binary73.F1E4.scan55_135
#check Binary73.F1E4.scan55_246
#check Binary73.F1E4.group55
#check Binary73.F1E4.scan56_123
#check Binary73.F1E4.scan56_124
#check Binary73.F1E4.scan56_125
#check Binary73.F1E4.scan56_135
#check Binary73.F1E4.scan56_246
#check Binary73.F1E4.group56
#check Binary73.F1E4.scan57_123
#check Binary73.F1E4.scan57_124
#check Binary73.F1E4.scan57_125
#check Binary73.F1E4.scan57_135
#check Binary73.F1E4.scan57_246
#check Binary73.F1E4.group57

#print axioms Binary73.F1E4.scan54_123
#print axioms Binary73.F1E4.scan54_124
#print axioms Binary73.F1E4.scan54_125
#print axioms Binary73.F1E4.scan54_135
#print axioms Binary73.F1E4.scan54_246
#print axioms Binary73.F1E4.group54
#print axioms Binary73.F1E4.scan55_123
#print axioms Binary73.F1E4.scan55_124
#print axioms Binary73.F1E4.scan55_125
#print axioms Binary73.F1E4.scan55_135
#print axioms Binary73.F1E4.scan55_246
#print axioms Binary73.F1E4.group55
#print axioms Binary73.F1E4.scan56_123
#print axioms Binary73.F1E4.scan56_124
#print axioms Binary73.F1E4.scan56_125
#print axioms Binary73.F1E4.scan56_135
#print axioms Binary73.F1E4.scan56_246
#print axioms Binary73.F1E4.group56
#print axioms Binary73.F1E4.scan57_123
#print axioms Binary73.F1E4.scan57_124
#print axioms Binary73.F1E4.scan57_125
#print axioms Binary73.F1E4.scan57_135
#print axioms Binary73.F1E4.scan57_246
#print axioms Binary73.F1E4.group57

end Binary73.F1E4
