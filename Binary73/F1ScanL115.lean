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

theorem scan38_123 : groupOK es123 Binary73.F1E7.fs38 = true := by decide +kernel
theorem scan38_124 : groupOK es124 Binary73.F1E7.fs38 = true := by decide +kernel
theorem scan38_125 : groupOK es125 Binary73.F1E7.fs38 = true := by decide +kernel
theorem scan38_135 : groupOK es135 Binary73.F1E7.fs38 = true := by decide +kernel
theorem scan38_246 : groupOK es246 Binary73.F1E7.fs38 = true := by decide +kernel

theorem group38 : groupOK blocks.flatten Binary73.F1E7.fs38 = true :=
  join_blocks Binary73.F1E7.fs38 scan38_123 scan38_124 scan38_125 scan38_135 scan38_246

theorem scan39_123 : groupOK es123 Binary73.F1E7.fs39 = true := by decide +kernel
theorem scan39_124 : groupOK es124 Binary73.F1E7.fs39 = true := by decide +kernel
theorem scan39_125 : groupOK es125 Binary73.F1E7.fs39 = true := by decide +kernel
theorem scan39_135 : groupOK es135 Binary73.F1E7.fs39 = true := by decide +kernel
theorem scan39_246 : groupOK es246 Binary73.F1E7.fs39 = true := by decide +kernel

theorem group39 : groupOK blocks.flatten Binary73.F1E7.fs39 = true :=
  join_blocks Binary73.F1E7.fs39 scan39_123 scan39_124 scan39_125 scan39_135 scan39_246

theorem scan40_123 : groupOK es123 Binary73.F1E7.fs40 = true := by decide +kernel
theorem scan40_124 : groupOK es124 Binary73.F1E7.fs40 = true := by decide +kernel
theorem scan40_125 : groupOK es125 Binary73.F1E7.fs40 = true := by decide +kernel
theorem scan40_135 : groupOK es135 Binary73.F1E7.fs40 = true := by decide +kernel
theorem scan40_246 : groupOK es246 Binary73.F1E7.fs40 = true := by decide +kernel

theorem group40 : groupOK blocks.flatten Binary73.F1E7.fs40 = true :=
  join_blocks Binary73.F1E7.fs40 scan40_123 scan40_124 scan40_125 scan40_135 scan40_246

theorem scan41_123 : groupOK es123 Binary73.F1E7.fs41 = true := by decide +kernel
theorem scan41_124 : groupOK es124 Binary73.F1E7.fs41 = true := by decide +kernel
theorem scan41_125 : groupOK es125 Binary73.F1E7.fs41 = true := by decide +kernel
theorem scan41_135 : groupOK es135 Binary73.F1E7.fs41 = true := by decide +kernel
theorem scan41_246 : groupOK es246 Binary73.F1E7.fs41 = true := by decide +kernel

theorem group41 : groupOK blocks.flatten Binary73.F1E7.fs41 = true :=
  join_blocks Binary73.F1E7.fs41 scan41_123 scan41_124 scan41_125 scan41_135 scan41_246

#check Binary73.F1E4.scan38_123
#check Binary73.F1E4.scan38_124
#check Binary73.F1E4.scan38_125
#check Binary73.F1E4.scan38_135
#check Binary73.F1E4.scan38_246
#check Binary73.F1E4.group38
#check Binary73.F1E4.scan39_123
#check Binary73.F1E4.scan39_124
#check Binary73.F1E4.scan39_125
#check Binary73.F1E4.scan39_135
#check Binary73.F1E4.scan39_246
#check Binary73.F1E4.group39
#check Binary73.F1E4.scan40_123
#check Binary73.F1E4.scan40_124
#check Binary73.F1E4.scan40_125
#check Binary73.F1E4.scan40_135
#check Binary73.F1E4.scan40_246
#check Binary73.F1E4.group40
#check Binary73.F1E4.scan41_123
#check Binary73.F1E4.scan41_124
#check Binary73.F1E4.scan41_125
#check Binary73.F1E4.scan41_135
#check Binary73.F1E4.scan41_246
#check Binary73.F1E4.group41

#print axioms Binary73.F1E4.scan38_123
#print axioms Binary73.F1E4.scan38_124
#print axioms Binary73.F1E4.scan38_125
#print axioms Binary73.F1E4.scan38_135
#print axioms Binary73.F1E4.scan38_246
#print axioms Binary73.F1E4.group38
#print axioms Binary73.F1E4.scan39_123
#print axioms Binary73.F1E4.scan39_124
#print axioms Binary73.F1E4.scan39_125
#print axioms Binary73.F1E4.scan39_135
#print axioms Binary73.F1E4.scan39_246
#print axioms Binary73.F1E4.group39
#print axioms Binary73.F1E4.scan40_123
#print axioms Binary73.F1E4.scan40_124
#print axioms Binary73.F1E4.scan40_125
#print axioms Binary73.F1E4.scan40_135
#print axioms Binary73.F1E4.scan40_246
#print axioms Binary73.F1E4.group40
#print axioms Binary73.F1E4.scan41_123
#print axioms Binary73.F1E4.scan41_124
#print axioms Binary73.F1E4.scan41_125
#print axioms Binary73.F1E4.scan41_135
#print axioms Binary73.F1E4.scan41_246
#print axioms Binary73.F1E4.group41

end Binary73.F1E4
