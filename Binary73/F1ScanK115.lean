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

theorem scan34_123 : groupOK es123 Binary73.F1E7.fs34 = true := by decide +kernel
theorem scan34_124 : groupOK es124 Binary73.F1E7.fs34 = true := by decide +kernel
theorem scan34_125 : groupOK es125 Binary73.F1E7.fs34 = true := by decide +kernel
theorem scan34_135 : groupOK es135 Binary73.F1E7.fs34 = true := by decide +kernel
theorem scan34_246 : groupOK es246 Binary73.F1E7.fs34 = true := by decide +kernel

theorem group34 : groupOK blocks.flatten Binary73.F1E7.fs34 = true :=
  join_blocks Binary73.F1E7.fs34 scan34_123 scan34_124 scan34_125 scan34_135 scan34_246

theorem scan35_123 : groupOK es123 Binary73.F1E7.fs35 = true := by decide +kernel
theorem scan35_124 : groupOK es124 Binary73.F1E7.fs35 = true := by decide +kernel
theorem scan35_125 : groupOK es125 Binary73.F1E7.fs35 = true := by decide +kernel
theorem scan35_135 : groupOK es135 Binary73.F1E7.fs35 = true := by decide +kernel
theorem scan35_246 : groupOK es246 Binary73.F1E7.fs35 = true := by decide +kernel

theorem group35 : groupOK blocks.flatten Binary73.F1E7.fs35 = true :=
  join_blocks Binary73.F1E7.fs35 scan35_123 scan35_124 scan35_125 scan35_135 scan35_246

theorem scan36_123 : groupOK es123 Binary73.F1E7.fs36 = true := by decide +kernel
theorem scan36_124 : groupOK es124 Binary73.F1E7.fs36 = true := by decide +kernel
theorem scan36_125 : groupOK es125 Binary73.F1E7.fs36 = true := by decide +kernel
theorem scan36_135 : groupOK es135 Binary73.F1E7.fs36 = true := by decide +kernel
theorem scan36_246 : groupOK es246 Binary73.F1E7.fs36 = true := by decide +kernel

theorem group36 : groupOK blocks.flatten Binary73.F1E7.fs36 = true :=
  join_blocks Binary73.F1E7.fs36 scan36_123 scan36_124 scan36_125 scan36_135 scan36_246

theorem scan37_123 : groupOK es123 Binary73.F1E7.fs37 = true := by decide +kernel
theorem scan37_124 : groupOK es124 Binary73.F1E7.fs37 = true := by decide +kernel
theorem scan37_125 : groupOK es125 Binary73.F1E7.fs37 = true := by decide +kernel
theorem scan37_135 : groupOK es135 Binary73.F1E7.fs37 = true := by decide +kernel
theorem scan37_246 : groupOK es246 Binary73.F1E7.fs37 = true := by decide +kernel

theorem group37 : groupOK blocks.flatten Binary73.F1E7.fs37 = true :=
  join_blocks Binary73.F1E7.fs37 scan37_123 scan37_124 scan37_125 scan37_135 scan37_246

#check Binary73.F1E4.scan34_123
#check Binary73.F1E4.scan34_124
#check Binary73.F1E4.scan34_125
#check Binary73.F1E4.scan34_135
#check Binary73.F1E4.scan34_246
#check Binary73.F1E4.group34
#check Binary73.F1E4.scan35_123
#check Binary73.F1E4.scan35_124
#check Binary73.F1E4.scan35_125
#check Binary73.F1E4.scan35_135
#check Binary73.F1E4.scan35_246
#check Binary73.F1E4.group35
#check Binary73.F1E4.scan36_123
#check Binary73.F1E4.scan36_124
#check Binary73.F1E4.scan36_125
#check Binary73.F1E4.scan36_135
#check Binary73.F1E4.scan36_246
#check Binary73.F1E4.group36
#check Binary73.F1E4.scan37_123
#check Binary73.F1E4.scan37_124
#check Binary73.F1E4.scan37_125
#check Binary73.F1E4.scan37_135
#check Binary73.F1E4.scan37_246
#check Binary73.F1E4.group37

#print axioms Binary73.F1E4.scan34_123
#print axioms Binary73.F1E4.scan34_124
#print axioms Binary73.F1E4.scan34_125
#print axioms Binary73.F1E4.scan34_135
#print axioms Binary73.F1E4.scan34_246
#print axioms Binary73.F1E4.group34
#print axioms Binary73.F1E4.scan35_123
#print axioms Binary73.F1E4.scan35_124
#print axioms Binary73.F1E4.scan35_125
#print axioms Binary73.F1E4.scan35_135
#print axioms Binary73.F1E4.scan35_246
#print axioms Binary73.F1E4.group35
#print axioms Binary73.F1E4.scan36_123
#print axioms Binary73.F1E4.scan36_124
#print axioms Binary73.F1E4.scan36_125
#print axioms Binary73.F1E4.scan36_135
#print axioms Binary73.F1E4.scan36_246
#print axioms Binary73.F1E4.group36
#print axioms Binary73.F1E4.scan37_123
#print axioms Binary73.F1E4.scan37_124
#print axioms Binary73.F1E4.scan37_125
#print axioms Binary73.F1E4.scan37_135
#print axioms Binary73.F1E4.scan37_246
#print axioms Binary73.F1E4.group37

end Binary73.F1E4
