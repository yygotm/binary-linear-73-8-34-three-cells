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

theorem scan58_1a : groupOK es1a Binary73.F1E7.fs58 = true := by decide +kernel
theorem scan58_1b : groupOK es1b Binary73.F1E7.fs58 = true := by decide +kernel
theorem scan58_1c : groupOK es1c Binary73.F1E7.fs58 = true := by decide +kernel
theorem scan58_1d : groupOK es1d Binary73.F1E7.fs58 = true := by decide +kernel
theorem scan58_2a : groupOK es2a Binary73.F1E7.fs58 = true := by decide +kernel
theorem scan58_2b : groupOK es2b Binary73.F1E7.fs58 = true := by decide +kernel
theorem scan58_2c : groupOK es2c Binary73.F1E7.fs58 = true := by decide +kernel
theorem scan58_2d : groupOK es2d Binary73.F1E7.fs58 = true := by decide +kernel

theorem group58 : groupOK blocks.flatten Binary73.F1E7.fs58 = true :=
  join_blocks Binary73.F1E7.fs58 scan58_1a scan58_1b scan58_1c scan58_1d scan58_2a scan58_2b scan58_2c scan58_2d

theorem scan59_1a : groupOK es1a Binary73.F1E7.fs59 = true := by decide +kernel
theorem scan59_1b : groupOK es1b Binary73.F1E7.fs59 = true := by decide +kernel
theorem scan59_1c : groupOK es1c Binary73.F1E7.fs59 = true := by decide +kernel
theorem scan59_1d : groupOK es1d Binary73.F1E7.fs59 = true := by decide +kernel
theorem scan59_2a : groupOK es2a Binary73.F1E7.fs59 = true := by decide +kernel
theorem scan59_2b : groupOK es2b Binary73.F1E7.fs59 = true := by decide +kernel
theorem scan59_2c : groupOK es2c Binary73.F1E7.fs59 = true := by decide +kernel
theorem scan59_2d : groupOK es2d Binary73.F1E7.fs59 = true := by decide +kernel

theorem group59 : groupOK blocks.flatten Binary73.F1E7.fs59 = true :=
  join_blocks Binary73.F1E7.fs59 scan59_1a scan59_1b scan59_1c scan59_1d scan59_2a scan59_2b scan59_2c scan59_2d

#check Binary73.F1E6.scan58_1a
#check Binary73.F1E6.scan58_1b
#check Binary73.F1E6.scan58_1c
#check Binary73.F1E6.scan58_1d
#check Binary73.F1E6.scan58_2a
#check Binary73.F1E6.scan58_2b
#check Binary73.F1E6.scan58_2c
#check Binary73.F1E6.scan58_2d
#check Binary73.F1E6.group58
#check Binary73.F1E6.scan59_1a
#check Binary73.F1E6.scan59_1b
#check Binary73.F1E6.scan59_1c
#check Binary73.F1E6.scan59_1d
#check Binary73.F1E6.scan59_2a
#check Binary73.F1E6.scan59_2b
#check Binary73.F1E6.scan59_2c
#check Binary73.F1E6.scan59_2d
#check Binary73.F1E6.group59

#print axioms Binary73.F1E6.scan58_1a
#print axioms Binary73.F1E6.scan58_1b
#print axioms Binary73.F1E6.scan58_1c
#print axioms Binary73.F1E6.scan58_1d
#print axioms Binary73.F1E6.scan58_2a
#print axioms Binary73.F1E6.scan58_2b
#print axioms Binary73.F1E6.scan58_2c
#print axioms Binary73.F1E6.scan58_2d
#print axioms Binary73.F1E6.group58
#print axioms Binary73.F1E6.scan59_1a
#print axioms Binary73.F1E6.scan59_1b
#print axioms Binary73.F1E6.scan59_1c
#print axioms Binary73.F1E6.scan59_1d
#print axioms Binary73.F1E6.scan59_2a
#print axioms Binary73.F1E6.scan59_2b
#print axioms Binary73.F1E6.scan59_2c
#print axioms Binary73.F1E6.scan59_2d
#print axioms Binary73.F1E6.group59

end Binary73.F1E6
