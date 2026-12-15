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

theorem scan0_1a : groupOK es1a Binary73.F1E7.fs0 = true := by decide +kernel
theorem scan0_1b : groupOK es1b Binary73.F1E7.fs0 = true := by decide +kernel
theorem scan0_1c : groupOK es1c Binary73.F1E7.fs0 = true := by decide +kernel
theorem scan0_1d : groupOK es1d Binary73.F1E7.fs0 = true := by decide +kernel
theorem scan0_2a : groupOK es2a Binary73.F1E7.fs0 = true := by decide +kernel
theorem scan0_2b : groupOK es2b Binary73.F1E7.fs0 = true := by decide +kernel
theorem scan0_2c : groupOK es2c Binary73.F1E7.fs0 = true := by decide +kernel
theorem scan0_2d : groupOK es2d Binary73.F1E7.fs0 = true := by decide +kernel

theorem group0 : groupOK blocks.flatten Binary73.F1E7.fs0 = true :=
  join_blocks Binary73.F1E7.fs0 scan0_1a scan0_1b scan0_1c scan0_1d scan0_2a scan0_2b scan0_2c scan0_2d

#check Binary73.F1E6.scan0_1a
#check Binary73.F1E6.scan0_1b
#check Binary73.F1E6.scan0_1c
#check Binary73.F1E6.scan0_1d
#check Binary73.F1E6.scan0_2a
#check Binary73.F1E6.scan0_2b
#check Binary73.F1E6.scan0_2c
#check Binary73.F1E6.scan0_2d
#check Binary73.F1E6.group0

#print axioms Binary73.F1E6.scan0_1a
#print axioms Binary73.F1E6.scan0_1b
#print axioms Binary73.F1E6.scan0_1c
#print axioms Binary73.F1E6.scan0_1d
#print axioms Binary73.F1E6.scan0_2a
#print axioms Binary73.F1E6.scan0_2b
#print axioms Binary73.F1E6.scan0_2c
#print axioms Binary73.F1E6.scan0_2d
#print axioms Binary73.F1E6.group0

end Binary73.F1E6
