import Binary73.F1Check114
import Binary73.F1ETable114
import Binary73.F1Tables113

namespace Binary73.F1E3
set_option maxHeartbeats 26000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem scan0_123 : groupOK es123 Binary73.F1E7.fs0 = true := by decide +kernel
theorem scan0_124 : groupOK es124 Binary73.F1E7.fs0 = true := by decide +kernel
theorem scan0_125 : groupOK es125 Binary73.F1E7.fs0 = true := by decide +kernel
theorem scan0_135 : groupOK es135 Binary73.F1E7.fs0 = true := by decide +kernel
theorem scan0_246 : groupOK es246 Binary73.F1E7.fs0 = true := by decide +kernel

theorem group0 : groupOK blocks.flatten Binary73.F1E7.fs0 = true :=
  join_blocks Binary73.F1E7.fs0 scan0_123 scan0_124 scan0_125 scan0_135 scan0_246

#check Binary73.F1E3.scan0_123
#check Binary73.F1E3.scan0_124
#check Binary73.F1E3.scan0_125
#check Binary73.F1E3.scan0_135
#check Binary73.F1E3.scan0_246
#check Binary73.F1E3.group0

#print axioms Binary73.F1E3.scan0_123
#print axioms Binary73.F1E3.scan0_124
#print axioms Binary73.F1E3.scan0_125
#print axioms Binary73.F1E3.scan0_135
#print axioms Binary73.F1E3.scan0_246
#print axioms Binary73.F1E3.group0

end Binary73.F1E3
