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

theorem scan13_123 : groupOK es123 Binary73.F1E7.fs13 = true := by decide +kernel
theorem scan13_124 : groupOK es124 Binary73.F1E7.fs13 = true := by decide +kernel
theorem scan13_125 : groupOK es125 Binary73.F1E7.fs13 = true := by decide +kernel
theorem scan13_135 : groupOK es135 Binary73.F1E7.fs13 = true := by decide +kernel
theorem scan13_246 : groupOK es246 Binary73.F1E7.fs13 = true := by decide +kernel

theorem group13 : groupOK blocks.flatten Binary73.F1E7.fs13 = true :=
  join_blocks Binary73.F1E7.fs13 scan13_123 scan13_124 scan13_125 scan13_135 scan13_246

theorem scan14_123 : groupOK es123 Binary73.F1E7.fs14 = true := by decide +kernel
theorem scan14_124 : groupOK es124 Binary73.F1E7.fs14 = true := by decide +kernel
theorem scan14_125 : groupOK es125 Binary73.F1E7.fs14 = true := by decide +kernel
theorem scan14_135 : groupOK es135 Binary73.F1E7.fs14 = true := by decide +kernel
theorem scan14_246 : groupOK es246 Binary73.F1E7.fs14 = true := by decide +kernel

theorem group14 : groupOK blocks.flatten Binary73.F1E7.fs14 = true :=
  join_blocks Binary73.F1E7.fs14 scan14_123 scan14_124 scan14_125 scan14_135 scan14_246

theorem scan15_123 : groupOK es123 Binary73.F1E7.fs15 = true := by decide +kernel
theorem scan15_124 : groupOK es124 Binary73.F1E7.fs15 = true := by decide +kernel
theorem scan15_125 : groupOK es125 Binary73.F1E7.fs15 = true := by decide +kernel
theorem scan15_135 : groupOK es135 Binary73.F1E7.fs15 = true := by decide +kernel
theorem scan15_246 : groupOK es246 Binary73.F1E7.fs15 = true := by decide +kernel

theorem group15 : groupOK blocks.flatten Binary73.F1E7.fs15 = true :=
  join_blocks Binary73.F1E7.fs15 scan15_123 scan15_124 scan15_125 scan15_135 scan15_246

theorem scan16_123 : groupOK es123 Binary73.F1E7.fs16 = true := by decide +kernel
theorem scan16_124 : groupOK es124 Binary73.F1E7.fs16 = true := by decide +kernel
theorem scan16_125 : groupOK es125 Binary73.F1E7.fs16 = true := by decide +kernel
theorem scan16_135 : groupOK es135 Binary73.F1E7.fs16 = true := by decide +kernel
theorem scan16_246 : groupOK es246 Binary73.F1E7.fs16 = true := by decide +kernel

theorem group16 : groupOK blocks.flatten Binary73.F1E7.fs16 = true :=
  join_blocks Binary73.F1E7.fs16 scan16_123 scan16_124 scan16_125 scan16_135 scan16_246

#check Binary73.F1E4.scan13_123
#check Binary73.F1E4.scan13_124
#check Binary73.F1E4.scan13_125
#check Binary73.F1E4.scan13_135
#check Binary73.F1E4.scan13_246
#check Binary73.F1E4.group13
#check Binary73.F1E4.scan14_123
#check Binary73.F1E4.scan14_124
#check Binary73.F1E4.scan14_125
#check Binary73.F1E4.scan14_135
#check Binary73.F1E4.scan14_246
#check Binary73.F1E4.group14
#check Binary73.F1E4.scan15_123
#check Binary73.F1E4.scan15_124
#check Binary73.F1E4.scan15_125
#check Binary73.F1E4.scan15_135
#check Binary73.F1E4.scan15_246
#check Binary73.F1E4.group15
#check Binary73.F1E4.scan16_123
#check Binary73.F1E4.scan16_124
#check Binary73.F1E4.scan16_125
#check Binary73.F1E4.scan16_135
#check Binary73.F1E4.scan16_246
#check Binary73.F1E4.group16

#print axioms Binary73.F1E4.scan13_123
#print axioms Binary73.F1E4.scan13_124
#print axioms Binary73.F1E4.scan13_125
#print axioms Binary73.F1E4.scan13_135
#print axioms Binary73.F1E4.scan13_246
#print axioms Binary73.F1E4.group13
#print axioms Binary73.F1E4.scan14_123
#print axioms Binary73.F1E4.scan14_124
#print axioms Binary73.F1E4.scan14_125
#print axioms Binary73.F1E4.scan14_135
#print axioms Binary73.F1E4.scan14_246
#print axioms Binary73.F1E4.group14
#print axioms Binary73.F1E4.scan15_123
#print axioms Binary73.F1E4.scan15_124
#print axioms Binary73.F1E4.scan15_125
#print axioms Binary73.F1E4.scan15_135
#print axioms Binary73.F1E4.scan15_246
#print axioms Binary73.F1E4.group15
#print axioms Binary73.F1E4.scan16_123
#print axioms Binary73.F1E4.scan16_124
#print axioms Binary73.F1E4.scan16_125
#print axioms Binary73.F1E4.scan16_135
#print axioms Binary73.F1E4.scan16_246
#print axioms Binary73.F1E4.group16

end Binary73.F1E4
