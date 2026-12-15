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

theorem scan21_123 : groupOK es123 Binary73.F1E7.fs21 = true := by decide +kernel
theorem scan21_124 : groupOK es124 Binary73.F1E7.fs21 = true := by decide +kernel
theorem scan21_125 : groupOK es125 Binary73.F1E7.fs21 = true := by decide +kernel
theorem scan21_135 : groupOK es135 Binary73.F1E7.fs21 = true := by decide +kernel
theorem scan21_246 : groupOK es246 Binary73.F1E7.fs21 = true := by decide +kernel

theorem group21 : groupOK blocks.flatten Binary73.F1E7.fs21 = true :=
  join_blocks Binary73.F1E7.fs21 scan21_123 scan21_124 scan21_125 scan21_135 scan21_246

theorem scan22_123 : groupOK es123 Binary73.F1E7.fs22 = true := by decide +kernel
theorem scan22_124 : groupOK es124 Binary73.F1E7.fs22 = true := by decide +kernel
theorem scan22_125 : groupOK es125 Binary73.F1E7.fs22 = true := by decide +kernel
theorem scan22_135 : groupOK es135 Binary73.F1E7.fs22 = true := by decide +kernel
theorem scan22_246 : groupOK es246 Binary73.F1E7.fs22 = true := by decide +kernel

theorem group22 : groupOK blocks.flatten Binary73.F1E7.fs22 = true :=
  join_blocks Binary73.F1E7.fs22 scan22_123 scan22_124 scan22_125 scan22_135 scan22_246

theorem scan23_123 : groupOK es123 Binary73.F1E7.fs23 = true := by decide +kernel
theorem scan23_124 : groupOK es124 Binary73.F1E7.fs23 = true := by decide +kernel
theorem scan23_125 : groupOK es125 Binary73.F1E7.fs23 = true := by decide +kernel
theorem scan23_135 : groupOK es135 Binary73.F1E7.fs23 = true := by decide +kernel
theorem scan23_246 : groupOK es246 Binary73.F1E7.fs23 = true := by decide +kernel

theorem group23 : groupOK blocks.flatten Binary73.F1E7.fs23 = true :=
  join_blocks Binary73.F1E7.fs23 scan23_123 scan23_124 scan23_125 scan23_135 scan23_246

theorem scan24_123 : groupOK es123 Binary73.F1E7.fs24 = true := by decide +kernel
theorem scan24_124 : groupOK es124 Binary73.F1E7.fs24 = true := by decide +kernel
theorem scan24_125 : groupOK es125 Binary73.F1E7.fs24 = true := by decide +kernel
theorem scan24_135 : groupOK es135 Binary73.F1E7.fs24 = true := by decide +kernel
theorem scan24_246 : groupOK es246 Binary73.F1E7.fs24 = true := by decide +kernel

theorem group24 : groupOK blocks.flatten Binary73.F1E7.fs24 = true :=
  join_blocks Binary73.F1E7.fs24 scan24_123 scan24_124 scan24_125 scan24_135 scan24_246

#check Binary73.F1E4.scan21_123
#check Binary73.F1E4.scan21_124
#check Binary73.F1E4.scan21_125
#check Binary73.F1E4.scan21_135
#check Binary73.F1E4.scan21_246
#check Binary73.F1E4.group21
#check Binary73.F1E4.scan22_123
#check Binary73.F1E4.scan22_124
#check Binary73.F1E4.scan22_125
#check Binary73.F1E4.scan22_135
#check Binary73.F1E4.scan22_246
#check Binary73.F1E4.group22
#check Binary73.F1E4.scan23_123
#check Binary73.F1E4.scan23_124
#check Binary73.F1E4.scan23_125
#check Binary73.F1E4.scan23_135
#check Binary73.F1E4.scan23_246
#check Binary73.F1E4.group23
#check Binary73.F1E4.scan24_123
#check Binary73.F1E4.scan24_124
#check Binary73.F1E4.scan24_125
#check Binary73.F1E4.scan24_135
#check Binary73.F1E4.scan24_246
#check Binary73.F1E4.group24

#print axioms Binary73.F1E4.scan21_123
#print axioms Binary73.F1E4.scan21_124
#print axioms Binary73.F1E4.scan21_125
#print axioms Binary73.F1E4.scan21_135
#print axioms Binary73.F1E4.scan21_246
#print axioms Binary73.F1E4.group21
#print axioms Binary73.F1E4.scan22_123
#print axioms Binary73.F1E4.scan22_124
#print axioms Binary73.F1E4.scan22_125
#print axioms Binary73.F1E4.scan22_135
#print axioms Binary73.F1E4.scan22_246
#print axioms Binary73.F1E4.group22
#print axioms Binary73.F1E4.scan23_123
#print axioms Binary73.F1E4.scan23_124
#print axioms Binary73.F1E4.scan23_125
#print axioms Binary73.F1E4.scan23_135
#print axioms Binary73.F1E4.scan23_246
#print axioms Binary73.F1E4.group23
#print axioms Binary73.F1E4.scan24_123
#print axioms Binary73.F1E4.scan24_124
#print axioms Binary73.F1E4.scan24_125
#print axioms Binary73.F1E4.scan24_135
#print axioms Binary73.F1E4.scan24_246
#print axioms Binary73.F1E4.group24

end Binary73.F1E4
