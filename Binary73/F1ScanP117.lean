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

theorem scan54_1a : groupOK es1a Binary73.F1E7.fs54 = true := by decide +kernel
theorem scan54_1b : groupOK es1b Binary73.F1E7.fs54 = true := by decide +kernel
theorem scan54_1c : groupOK es1c Binary73.F1E7.fs54 = true := by decide +kernel
theorem scan54_1d : groupOK es1d Binary73.F1E7.fs54 = true := by decide +kernel
theorem scan54_2a : groupOK es2a Binary73.F1E7.fs54 = true := by decide +kernel
theorem scan54_2b : groupOK es2b Binary73.F1E7.fs54 = true := by decide +kernel
theorem scan54_2c : groupOK es2c Binary73.F1E7.fs54 = true := by decide +kernel
theorem scan54_2d : groupOK es2d Binary73.F1E7.fs54 = true := by decide +kernel

theorem group54 : groupOK blocks.flatten Binary73.F1E7.fs54 = true :=
  join_blocks Binary73.F1E7.fs54 scan54_1a scan54_1b scan54_1c scan54_1d scan54_2a scan54_2b scan54_2c scan54_2d

theorem scan55_1a : groupOK es1a Binary73.F1E7.fs55 = true := by decide +kernel
theorem scan55_1b : groupOK es1b Binary73.F1E7.fs55 = true := by decide +kernel
theorem scan55_1c : groupOK es1c Binary73.F1E7.fs55 = true := by decide +kernel
theorem scan55_1d : groupOK es1d Binary73.F1E7.fs55 = true := by decide +kernel
theorem scan55_2a : groupOK es2a Binary73.F1E7.fs55 = true := by decide +kernel
theorem scan55_2b : groupOK es2b Binary73.F1E7.fs55 = true := by decide +kernel
theorem scan55_2c : groupOK es2c Binary73.F1E7.fs55 = true := by decide +kernel
theorem scan55_2d : groupOK es2d Binary73.F1E7.fs55 = true := by decide +kernel

theorem group55 : groupOK blocks.flatten Binary73.F1E7.fs55 = true :=
  join_blocks Binary73.F1E7.fs55 scan55_1a scan55_1b scan55_1c scan55_1d scan55_2a scan55_2b scan55_2c scan55_2d

theorem scan56_1a : groupOK es1a Binary73.F1E7.fs56 = true := by decide +kernel
theorem scan56_1b : groupOK es1b Binary73.F1E7.fs56 = true := by decide +kernel
theorem scan56_1c : groupOK es1c Binary73.F1E7.fs56 = true := by decide +kernel
theorem scan56_1d : groupOK es1d Binary73.F1E7.fs56 = true := by decide +kernel
theorem scan56_2a : groupOK es2a Binary73.F1E7.fs56 = true := by decide +kernel
theorem scan56_2b : groupOK es2b Binary73.F1E7.fs56 = true := by decide +kernel
theorem scan56_2c : groupOK es2c Binary73.F1E7.fs56 = true := by decide +kernel
theorem scan56_2d : groupOK es2d Binary73.F1E7.fs56 = true := by decide +kernel

theorem group56 : groupOK blocks.flatten Binary73.F1E7.fs56 = true :=
  join_blocks Binary73.F1E7.fs56 scan56_1a scan56_1b scan56_1c scan56_1d scan56_2a scan56_2b scan56_2c scan56_2d

theorem scan57_1a : groupOK es1a Binary73.F1E7.fs57 = true := by decide +kernel
theorem scan57_1b : groupOK es1b Binary73.F1E7.fs57 = true := by decide +kernel
theorem scan57_1c : groupOK es1c Binary73.F1E7.fs57 = true := by decide +kernel
theorem scan57_1d : groupOK es1d Binary73.F1E7.fs57 = true := by decide +kernel
theorem scan57_2a : groupOK es2a Binary73.F1E7.fs57 = true := by decide +kernel
theorem scan57_2b : groupOK es2b Binary73.F1E7.fs57 = true := by decide +kernel
theorem scan57_2c : groupOK es2c Binary73.F1E7.fs57 = true := by decide +kernel
theorem scan57_2d : groupOK es2d Binary73.F1E7.fs57 = true := by decide +kernel

theorem group57 : groupOK blocks.flatten Binary73.F1E7.fs57 = true :=
  join_blocks Binary73.F1E7.fs57 scan57_1a scan57_1b scan57_1c scan57_1d scan57_2a scan57_2b scan57_2c scan57_2d

#check Binary73.F1E6.scan54_1a
#check Binary73.F1E6.scan54_1b
#check Binary73.F1E6.scan54_1c
#check Binary73.F1E6.scan54_1d
#check Binary73.F1E6.scan54_2a
#check Binary73.F1E6.scan54_2b
#check Binary73.F1E6.scan54_2c
#check Binary73.F1E6.scan54_2d
#check Binary73.F1E6.group54
#check Binary73.F1E6.scan55_1a
#check Binary73.F1E6.scan55_1b
#check Binary73.F1E6.scan55_1c
#check Binary73.F1E6.scan55_1d
#check Binary73.F1E6.scan55_2a
#check Binary73.F1E6.scan55_2b
#check Binary73.F1E6.scan55_2c
#check Binary73.F1E6.scan55_2d
#check Binary73.F1E6.group55
#check Binary73.F1E6.scan56_1a
#check Binary73.F1E6.scan56_1b
#check Binary73.F1E6.scan56_1c
#check Binary73.F1E6.scan56_1d
#check Binary73.F1E6.scan56_2a
#check Binary73.F1E6.scan56_2b
#check Binary73.F1E6.scan56_2c
#check Binary73.F1E6.scan56_2d
#check Binary73.F1E6.group56
#check Binary73.F1E6.scan57_1a
#check Binary73.F1E6.scan57_1b
#check Binary73.F1E6.scan57_1c
#check Binary73.F1E6.scan57_1d
#check Binary73.F1E6.scan57_2a
#check Binary73.F1E6.scan57_2b
#check Binary73.F1E6.scan57_2c
#check Binary73.F1E6.scan57_2d
#check Binary73.F1E6.group57

#print axioms Binary73.F1E6.scan54_1a
#print axioms Binary73.F1E6.scan54_1b
#print axioms Binary73.F1E6.scan54_1c
#print axioms Binary73.F1E6.scan54_1d
#print axioms Binary73.F1E6.scan54_2a
#print axioms Binary73.F1E6.scan54_2b
#print axioms Binary73.F1E6.scan54_2c
#print axioms Binary73.F1E6.scan54_2d
#print axioms Binary73.F1E6.group54
#print axioms Binary73.F1E6.scan55_1a
#print axioms Binary73.F1E6.scan55_1b
#print axioms Binary73.F1E6.scan55_1c
#print axioms Binary73.F1E6.scan55_1d
#print axioms Binary73.F1E6.scan55_2a
#print axioms Binary73.F1E6.scan55_2b
#print axioms Binary73.F1E6.scan55_2c
#print axioms Binary73.F1E6.scan55_2d
#print axioms Binary73.F1E6.group55
#print axioms Binary73.F1E6.scan56_1a
#print axioms Binary73.F1E6.scan56_1b
#print axioms Binary73.F1E6.scan56_1c
#print axioms Binary73.F1E6.scan56_1d
#print axioms Binary73.F1E6.scan56_2a
#print axioms Binary73.F1E6.scan56_2b
#print axioms Binary73.F1E6.scan56_2c
#print axioms Binary73.F1E6.scan56_2d
#print axioms Binary73.F1E6.group56
#print axioms Binary73.F1E6.scan57_1a
#print axioms Binary73.F1E6.scan57_1b
#print axioms Binary73.F1E6.scan57_1c
#print axioms Binary73.F1E6.scan57_1d
#print axioms Binary73.F1E6.scan57_2a
#print axioms Binary73.F1E6.scan57_2b
#print axioms Binary73.F1E6.scan57_2c
#print axioms Binary73.F1E6.scan57_2d
#print axioms Binary73.F1E6.group57

end Binary73.F1E6
