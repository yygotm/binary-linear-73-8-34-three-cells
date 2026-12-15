import Binary73.F1Check114
import Binary73.F1ETable114
import Binary73.F1Tables113

namespace Binary73.F1E3
set_option maxHeartbeats 26000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem scan32_123 : groupOK es123 Binary73.F1E7.fs32 = true := by decide +kernel
theorem scan32_124 : groupOK es124 Binary73.F1E7.fs32 = true := by decide +kernel
theorem scan32_125 : groupOK es125 Binary73.F1E7.fs32 = true := by decide +kernel
theorem scan32_135 : groupOK es135 Binary73.F1E7.fs32 = true := by decide +kernel
theorem scan32_246 : groupOK es246 Binary73.F1E7.fs32 = true := by decide +kernel

theorem group32 : groupOK blocks.flatten Binary73.F1E7.fs32 = true :=
  join_blocks Binary73.F1E7.fs32 scan32_123 scan32_124 scan32_125 scan32_135 scan32_246

#check Binary73.F1E3.scan32_123
#check Binary73.F1E3.scan32_124
#check Binary73.F1E3.scan32_125
#check Binary73.F1E3.scan32_135
#check Binary73.F1E3.scan32_246
#check Binary73.F1E3.group32

#print axioms Binary73.F1E3.scan32_123
#print axioms Binary73.F1E3.scan32_124
#print axioms Binary73.F1E3.scan32_125
#print axioms Binary73.F1E3.scan32_135
#print axioms Binary73.F1E3.scan32_246
#print axioms Binary73.F1E3.group32

end Binary73.F1E3
