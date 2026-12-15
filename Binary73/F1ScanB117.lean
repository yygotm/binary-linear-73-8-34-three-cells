import Binary73.F1Check117
import Binary73.F1ETable117
import Binary73.F1Tables113
import Binary73.F1TableA117
import Binary73.F1TableB117
import Binary73.F1TableC117
import Binary73.F1TableD117
import Binary73.F1TableE117
import Binary73.F1TableF117
import Binary73.F1TableG117
import Binary73.F1TableH117

namespace Binary73.F1E6
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem scan32_1a : groupOK es1a Binary73.F1E7.fs32 = true := by decide +kernel
theorem scan32_1b : groupOK es1b Binary73.F1E7.fs32 = true := by decide +kernel
theorem scan32_1c : groupOK es1c Binary73.F1E7.fs32 = true := by decide +kernel
theorem scan32_1d : groupOK es1d Binary73.F1E7.fs32 = true := by decide +kernel
theorem scan32_2a : groupOK es2a Binary73.F1E7.fs32 = true := by decide +kernel
theorem scan32_2b : groupOK es2b Binary73.F1E7.fs32 = true := by decide +kernel
theorem scan32_2c : groupOK es2c Binary73.F1E7.fs32 = true := by decide +kernel
theorem scan32_2d : groupOK es2d Binary73.F1E7.fs32 = true := by decide +kernel

theorem group32 : groupOK blocks.flatten Binary73.F1E7.fs32 = true :=
  join_blocks Binary73.F1E7.fs32 scan32_1a scan32_1b scan32_1c scan32_1d scan32_2a scan32_2b scan32_2c scan32_2d

#check Binary73.F1E6.scan32_1a
#check Binary73.F1E6.scan32_1b
#check Binary73.F1E6.scan32_1c
#check Binary73.F1E6.scan32_1d
#check Binary73.F1E6.scan32_2a
#check Binary73.F1E6.scan32_2b
#check Binary73.F1E6.scan32_2c
#check Binary73.F1E6.scan32_2d
#check Binary73.F1E6.group32

#print axioms Binary73.F1E6.scan32_1a
#print axioms Binary73.F1E6.scan32_1b
#print axioms Binary73.F1E6.scan32_1c
#print axioms Binary73.F1E6.scan32_1d
#print axioms Binary73.F1E6.scan32_2a
#print axioms Binary73.F1E6.scan32_2b
#print axioms Binary73.F1E6.scan32_2c
#print axioms Binary73.F1E6.scan32_2d
#print axioms Binary73.F1E6.group32

end Binary73.F1E6
