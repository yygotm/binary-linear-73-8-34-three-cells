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

theorem scan13_1a : groupOK es1a Binary73.F1E7.fs13 = true := by decide +kernel
theorem scan13_1b : groupOK es1b Binary73.F1E7.fs13 = true := by decide +kernel
theorem scan13_1c : groupOK es1c Binary73.F1E7.fs13 = true := by decide +kernel
theorem scan13_1d : groupOK es1d Binary73.F1E7.fs13 = true := by decide +kernel
theorem scan13_2a : groupOK es2a Binary73.F1E7.fs13 = true := by decide +kernel
theorem scan13_2b : groupOK es2b Binary73.F1E7.fs13 = true := by decide +kernel
theorem scan13_2c : groupOK es2c Binary73.F1E7.fs13 = true := by decide +kernel
theorem scan13_2d : groupOK es2d Binary73.F1E7.fs13 = true := by decide +kernel

theorem group13 : groupOK blocks.flatten Binary73.F1E7.fs13 = true :=
  join_blocks Binary73.F1E7.fs13 scan13_1a scan13_1b scan13_1c scan13_1d scan13_2a scan13_2b scan13_2c scan13_2d

theorem scan14_1a : groupOK es1a Binary73.F1E7.fs14 = true := by decide +kernel
theorem scan14_1b : groupOK es1b Binary73.F1E7.fs14 = true := by decide +kernel
theorem scan14_1c : groupOK es1c Binary73.F1E7.fs14 = true := by decide +kernel
theorem scan14_1d : groupOK es1d Binary73.F1E7.fs14 = true := by decide +kernel
theorem scan14_2a : groupOK es2a Binary73.F1E7.fs14 = true := by decide +kernel
theorem scan14_2b : groupOK es2b Binary73.F1E7.fs14 = true := by decide +kernel
theorem scan14_2c : groupOK es2c Binary73.F1E7.fs14 = true := by decide +kernel
theorem scan14_2d : groupOK es2d Binary73.F1E7.fs14 = true := by decide +kernel

theorem group14 : groupOK blocks.flatten Binary73.F1E7.fs14 = true :=
  join_blocks Binary73.F1E7.fs14 scan14_1a scan14_1b scan14_1c scan14_1d scan14_2a scan14_2b scan14_2c scan14_2d

theorem scan15_1a : groupOK es1a Binary73.F1E7.fs15 = true := by decide +kernel
theorem scan15_1b : groupOK es1b Binary73.F1E7.fs15 = true := by decide +kernel
theorem scan15_1c : groupOK es1c Binary73.F1E7.fs15 = true := by decide +kernel
theorem scan15_1d : groupOK es1d Binary73.F1E7.fs15 = true := by decide +kernel
theorem scan15_2a : groupOK es2a Binary73.F1E7.fs15 = true := by decide +kernel
theorem scan15_2b : groupOK es2b Binary73.F1E7.fs15 = true := by decide +kernel
theorem scan15_2c : groupOK es2c Binary73.F1E7.fs15 = true := by decide +kernel
theorem scan15_2d : groupOK es2d Binary73.F1E7.fs15 = true := by decide +kernel

theorem group15 : groupOK blocks.flatten Binary73.F1E7.fs15 = true :=
  join_blocks Binary73.F1E7.fs15 scan15_1a scan15_1b scan15_1c scan15_1d scan15_2a scan15_2b scan15_2c scan15_2d

theorem scan16_1a : groupOK es1a Binary73.F1E7.fs16 = true := by decide +kernel
theorem scan16_1b : groupOK es1b Binary73.F1E7.fs16 = true := by decide +kernel
theorem scan16_1c : groupOK es1c Binary73.F1E7.fs16 = true := by decide +kernel
theorem scan16_1d : groupOK es1d Binary73.F1E7.fs16 = true := by decide +kernel
theorem scan16_2a : groupOK es2a Binary73.F1E7.fs16 = true := by decide +kernel
theorem scan16_2b : groupOK es2b Binary73.F1E7.fs16 = true := by decide +kernel
theorem scan16_2c : groupOK es2c Binary73.F1E7.fs16 = true := by decide +kernel
theorem scan16_2d : groupOK es2d Binary73.F1E7.fs16 = true := by decide +kernel

theorem group16 : groupOK blocks.flatten Binary73.F1E7.fs16 = true :=
  join_blocks Binary73.F1E7.fs16 scan16_1a scan16_1b scan16_1c scan16_1d scan16_2a scan16_2b scan16_2c scan16_2d

#check Binary73.F1E6.scan13_1a
#check Binary73.F1E6.scan13_1b
#check Binary73.F1E6.scan13_1c
#check Binary73.F1E6.scan13_1d
#check Binary73.F1E6.scan13_2a
#check Binary73.F1E6.scan13_2b
#check Binary73.F1E6.scan13_2c
#check Binary73.F1E6.scan13_2d
#check Binary73.F1E6.group13
#check Binary73.F1E6.scan14_1a
#check Binary73.F1E6.scan14_1b
#check Binary73.F1E6.scan14_1c
#check Binary73.F1E6.scan14_1d
#check Binary73.F1E6.scan14_2a
#check Binary73.F1E6.scan14_2b
#check Binary73.F1E6.scan14_2c
#check Binary73.F1E6.scan14_2d
#check Binary73.F1E6.group14
#check Binary73.F1E6.scan15_1a
#check Binary73.F1E6.scan15_1b
#check Binary73.F1E6.scan15_1c
#check Binary73.F1E6.scan15_1d
#check Binary73.F1E6.scan15_2a
#check Binary73.F1E6.scan15_2b
#check Binary73.F1E6.scan15_2c
#check Binary73.F1E6.scan15_2d
#check Binary73.F1E6.group15
#check Binary73.F1E6.scan16_1a
#check Binary73.F1E6.scan16_1b
#check Binary73.F1E6.scan16_1c
#check Binary73.F1E6.scan16_1d
#check Binary73.F1E6.scan16_2a
#check Binary73.F1E6.scan16_2b
#check Binary73.F1E6.scan16_2c
#check Binary73.F1E6.scan16_2d
#check Binary73.F1E6.group16

#print axioms Binary73.F1E6.scan13_1a
#print axioms Binary73.F1E6.scan13_1b
#print axioms Binary73.F1E6.scan13_1c
#print axioms Binary73.F1E6.scan13_1d
#print axioms Binary73.F1E6.scan13_2a
#print axioms Binary73.F1E6.scan13_2b
#print axioms Binary73.F1E6.scan13_2c
#print axioms Binary73.F1E6.scan13_2d
#print axioms Binary73.F1E6.group13
#print axioms Binary73.F1E6.scan14_1a
#print axioms Binary73.F1E6.scan14_1b
#print axioms Binary73.F1E6.scan14_1c
#print axioms Binary73.F1E6.scan14_1d
#print axioms Binary73.F1E6.scan14_2a
#print axioms Binary73.F1E6.scan14_2b
#print axioms Binary73.F1E6.scan14_2c
#print axioms Binary73.F1E6.scan14_2d
#print axioms Binary73.F1E6.group14
#print axioms Binary73.F1E6.scan15_1a
#print axioms Binary73.F1E6.scan15_1b
#print axioms Binary73.F1E6.scan15_1c
#print axioms Binary73.F1E6.scan15_1d
#print axioms Binary73.F1E6.scan15_2a
#print axioms Binary73.F1E6.scan15_2b
#print axioms Binary73.F1E6.scan15_2c
#print axioms Binary73.F1E6.scan15_2d
#print axioms Binary73.F1E6.group15
#print axioms Binary73.F1E6.scan16_1a
#print axioms Binary73.F1E6.scan16_1b
#print axioms Binary73.F1E6.scan16_1c
#print axioms Binary73.F1E6.scan16_1d
#print axioms Binary73.F1E6.scan16_2a
#print axioms Binary73.F1E6.scan16_2b
#print axioms Binary73.F1E6.scan16_2c
#print axioms Binary73.F1E6.scan16_2d
#print axioms Binary73.F1E6.group16

end Binary73.F1E6
