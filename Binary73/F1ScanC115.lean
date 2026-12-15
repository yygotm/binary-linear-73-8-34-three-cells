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

theorem scan1_123 : groupOK es123 Binary73.F1E7.fs1 = true := by decide +kernel
theorem scan1_124 : groupOK es124 Binary73.F1E7.fs1 = true := by decide +kernel
theorem scan1_125 : groupOK es125 Binary73.F1E7.fs1 = true := by decide +kernel
theorem scan1_135 : groupOK es135 Binary73.F1E7.fs1 = true := by decide +kernel
theorem scan1_246 : groupOK es246 Binary73.F1E7.fs1 = true := by decide +kernel

theorem group1 : groupOK blocks.flatten Binary73.F1E7.fs1 = true :=
  join_blocks Binary73.F1E7.fs1 scan1_123 scan1_124 scan1_125 scan1_135 scan1_246

theorem scan2_123 : groupOK es123 Binary73.F1E7.fs2 = true := by decide +kernel
theorem scan2_124 : groupOK es124 Binary73.F1E7.fs2 = true := by decide +kernel
theorem scan2_125 : groupOK es125 Binary73.F1E7.fs2 = true := by decide +kernel
theorem scan2_135 : groupOK es135 Binary73.F1E7.fs2 = true := by decide +kernel
theorem scan2_246 : groupOK es246 Binary73.F1E7.fs2 = true := by decide +kernel

theorem group2 : groupOK blocks.flatten Binary73.F1E7.fs2 = true :=
  join_blocks Binary73.F1E7.fs2 scan2_123 scan2_124 scan2_125 scan2_135 scan2_246

theorem scan3_123 : groupOK es123 Binary73.F1E7.fs3 = true := by decide +kernel
theorem scan3_124 : groupOK es124 Binary73.F1E7.fs3 = true := by decide +kernel
theorem scan3_125 : groupOK es125 Binary73.F1E7.fs3 = true := by decide +kernel
theorem scan3_135 : groupOK es135 Binary73.F1E7.fs3 = true := by decide +kernel
theorem scan3_246 : groupOK es246 Binary73.F1E7.fs3 = true := by decide +kernel

theorem group3 : groupOK blocks.flatten Binary73.F1E7.fs3 = true :=
  join_blocks Binary73.F1E7.fs3 scan3_123 scan3_124 scan3_125 scan3_135 scan3_246

theorem scan4_123 : groupOK es123 Binary73.F1E7.fs4 = true := by decide +kernel
theorem scan4_124 : groupOK es124 Binary73.F1E7.fs4 = true := by decide +kernel
theorem scan4_125 : groupOK es125 Binary73.F1E7.fs4 = true := by decide +kernel
theorem scan4_135 : groupOK es135 Binary73.F1E7.fs4 = true := by decide +kernel
theorem scan4_246 : groupOK es246 Binary73.F1E7.fs4 = true := by decide +kernel

theorem group4 : groupOK blocks.flatten Binary73.F1E7.fs4 = true :=
  join_blocks Binary73.F1E7.fs4 scan4_123 scan4_124 scan4_125 scan4_135 scan4_246

#check Binary73.F1E4.scan1_123
#check Binary73.F1E4.scan1_124
#check Binary73.F1E4.scan1_125
#check Binary73.F1E4.scan1_135
#check Binary73.F1E4.scan1_246
#check Binary73.F1E4.group1
#check Binary73.F1E4.scan2_123
#check Binary73.F1E4.scan2_124
#check Binary73.F1E4.scan2_125
#check Binary73.F1E4.scan2_135
#check Binary73.F1E4.scan2_246
#check Binary73.F1E4.group2
#check Binary73.F1E4.scan3_123
#check Binary73.F1E4.scan3_124
#check Binary73.F1E4.scan3_125
#check Binary73.F1E4.scan3_135
#check Binary73.F1E4.scan3_246
#check Binary73.F1E4.group3
#check Binary73.F1E4.scan4_123
#check Binary73.F1E4.scan4_124
#check Binary73.F1E4.scan4_125
#check Binary73.F1E4.scan4_135
#check Binary73.F1E4.scan4_246
#check Binary73.F1E4.group4

#print axioms Binary73.F1E4.scan1_123
#print axioms Binary73.F1E4.scan1_124
#print axioms Binary73.F1E4.scan1_125
#print axioms Binary73.F1E4.scan1_135
#print axioms Binary73.F1E4.scan1_246
#print axioms Binary73.F1E4.group1
#print axioms Binary73.F1E4.scan2_123
#print axioms Binary73.F1E4.scan2_124
#print axioms Binary73.F1E4.scan2_125
#print axioms Binary73.F1E4.scan2_135
#print axioms Binary73.F1E4.scan2_246
#print axioms Binary73.F1E4.group2
#print axioms Binary73.F1E4.scan3_123
#print axioms Binary73.F1E4.scan3_124
#print axioms Binary73.F1E4.scan3_125
#print axioms Binary73.F1E4.scan3_135
#print axioms Binary73.F1E4.scan3_246
#print axioms Binary73.F1E4.group3
#print axioms Binary73.F1E4.scan4_123
#print axioms Binary73.F1E4.scan4_124
#print axioms Binary73.F1E4.scan4_125
#print axioms Binary73.F1E4.scan4_135
#print axioms Binary73.F1E4.scan4_246
#print axioms Binary73.F1E4.group4

end Binary73.F1E4
