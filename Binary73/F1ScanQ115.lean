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

theorem scan58_123 : groupOK es123 Binary73.F1E7.fs58 = true := by decide +kernel
theorem scan58_124 : groupOK es124 Binary73.F1E7.fs58 = true := by decide +kernel
theorem scan58_125 : groupOK es125 Binary73.F1E7.fs58 = true := by decide +kernel
theorem scan58_135 : groupOK es135 Binary73.F1E7.fs58 = true := by decide +kernel
theorem scan58_246 : groupOK es246 Binary73.F1E7.fs58 = true := by decide +kernel

theorem group58 : groupOK blocks.flatten Binary73.F1E7.fs58 = true :=
  join_blocks Binary73.F1E7.fs58 scan58_123 scan58_124 scan58_125 scan58_135 scan58_246

theorem scan59_123 : groupOK es123 Binary73.F1E7.fs59 = true := by decide +kernel
theorem scan59_124 : groupOK es124 Binary73.F1E7.fs59 = true := by decide +kernel
theorem scan59_125 : groupOK es125 Binary73.F1E7.fs59 = true := by decide +kernel
theorem scan59_135 : groupOK es135 Binary73.F1E7.fs59 = true := by decide +kernel
theorem scan59_246 : groupOK es246 Binary73.F1E7.fs59 = true := by decide +kernel

theorem group59 : groupOK blocks.flatten Binary73.F1E7.fs59 = true :=
  join_blocks Binary73.F1E7.fs59 scan59_123 scan59_124 scan59_125 scan59_135 scan59_246

#check Binary73.F1E4.scan58_123
#check Binary73.F1E4.scan58_124
#check Binary73.F1E4.scan58_125
#check Binary73.F1E4.scan58_135
#check Binary73.F1E4.scan58_246
#check Binary73.F1E4.group58
#check Binary73.F1E4.scan59_123
#check Binary73.F1E4.scan59_124
#check Binary73.F1E4.scan59_125
#check Binary73.F1E4.scan59_135
#check Binary73.F1E4.scan59_246
#check Binary73.F1E4.group59

#print axioms Binary73.F1E4.scan58_123
#print axioms Binary73.F1E4.scan58_124
#print axioms Binary73.F1E4.scan58_125
#print axioms Binary73.F1E4.scan58_135
#print axioms Binary73.F1E4.scan58_246
#print axioms Binary73.F1E4.group58
#print axioms Binary73.F1E4.scan59_123
#print axioms Binary73.F1E4.scan59_124
#print axioms Binary73.F1E4.scan59_125
#print axioms Binary73.F1E4.scan59_135
#print axioms Binary73.F1E4.scan59_246
#print axioms Binary73.F1E4.group59

end Binary73.F1E4
