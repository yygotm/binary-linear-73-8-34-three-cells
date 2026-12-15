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

theorem scan34_1a : groupOK es1a Binary73.F1E7.fs34 = true := by decide +kernel
theorem scan34_1b : groupOK es1b Binary73.F1E7.fs34 = true := by decide +kernel
theorem scan34_1c : groupOK es1c Binary73.F1E7.fs34 = true := by decide +kernel
theorem scan34_1d : groupOK es1d Binary73.F1E7.fs34 = true := by decide +kernel
theorem scan34_2a : groupOK es2a Binary73.F1E7.fs34 = true := by decide +kernel
theorem scan34_2b : groupOK es2b Binary73.F1E7.fs34 = true := by decide +kernel
theorem scan34_2c : groupOK es2c Binary73.F1E7.fs34 = true := by decide +kernel
theorem scan34_2d : groupOK es2d Binary73.F1E7.fs34 = true := by decide +kernel

theorem group34 : groupOK blocks.flatten Binary73.F1E7.fs34 = true :=
  join_blocks Binary73.F1E7.fs34 scan34_1a scan34_1b scan34_1c scan34_1d scan34_2a scan34_2b scan34_2c scan34_2d

theorem scan35_1a : groupOK es1a Binary73.F1E7.fs35 = true := by decide +kernel
theorem scan35_1b : groupOK es1b Binary73.F1E7.fs35 = true := by decide +kernel
theorem scan35_1c : groupOK es1c Binary73.F1E7.fs35 = true := by decide +kernel
theorem scan35_1d : groupOK es1d Binary73.F1E7.fs35 = true := by decide +kernel
theorem scan35_2a : groupOK es2a Binary73.F1E7.fs35 = true := by decide +kernel
theorem scan35_2b : groupOK es2b Binary73.F1E7.fs35 = true := by decide +kernel
theorem scan35_2c : groupOK es2c Binary73.F1E7.fs35 = true := by decide +kernel
theorem scan35_2d : groupOK es2d Binary73.F1E7.fs35 = true := by decide +kernel

theorem group35 : groupOK blocks.flatten Binary73.F1E7.fs35 = true :=
  join_blocks Binary73.F1E7.fs35 scan35_1a scan35_1b scan35_1c scan35_1d scan35_2a scan35_2b scan35_2c scan35_2d

theorem scan36_1a : groupOK es1a Binary73.F1E7.fs36 = true := by decide +kernel
theorem scan36_1b : groupOK es1b Binary73.F1E7.fs36 = true := by decide +kernel
theorem scan36_1c : groupOK es1c Binary73.F1E7.fs36 = true := by decide +kernel
theorem scan36_1d : groupOK es1d Binary73.F1E7.fs36 = true := by decide +kernel
theorem scan36_2a : groupOK es2a Binary73.F1E7.fs36 = true := by decide +kernel
theorem scan36_2b : groupOK es2b Binary73.F1E7.fs36 = true := by decide +kernel
theorem scan36_2c : groupOK es2c Binary73.F1E7.fs36 = true := by decide +kernel
theorem scan36_2d : groupOK es2d Binary73.F1E7.fs36 = true := by decide +kernel

theorem group36 : groupOK blocks.flatten Binary73.F1E7.fs36 = true :=
  join_blocks Binary73.F1E7.fs36 scan36_1a scan36_1b scan36_1c scan36_1d scan36_2a scan36_2b scan36_2c scan36_2d

theorem scan37_1a : groupOK es1a Binary73.F1E7.fs37 = true := by decide +kernel
theorem scan37_1b : groupOK es1b Binary73.F1E7.fs37 = true := by decide +kernel
theorem scan37_1c : groupOK es1c Binary73.F1E7.fs37 = true := by decide +kernel
theorem scan37_1d : groupOK es1d Binary73.F1E7.fs37 = true := by decide +kernel
theorem scan37_2a : groupOK es2a Binary73.F1E7.fs37 = true := by decide +kernel
theorem scan37_2b : groupOK es2b Binary73.F1E7.fs37 = true := by decide +kernel
theorem scan37_2c : groupOK es2c Binary73.F1E7.fs37 = true := by decide +kernel
theorem scan37_2d : groupOK es2d Binary73.F1E7.fs37 = true := by decide +kernel

theorem group37 : groupOK blocks.flatten Binary73.F1E7.fs37 = true :=
  join_blocks Binary73.F1E7.fs37 scan37_1a scan37_1b scan37_1c scan37_1d scan37_2a scan37_2b scan37_2c scan37_2d

#check Binary73.F1E6.scan34_1a
#check Binary73.F1E6.scan34_1b
#check Binary73.F1E6.scan34_1c
#check Binary73.F1E6.scan34_1d
#check Binary73.F1E6.scan34_2a
#check Binary73.F1E6.scan34_2b
#check Binary73.F1E6.scan34_2c
#check Binary73.F1E6.scan34_2d
#check Binary73.F1E6.group34
#check Binary73.F1E6.scan35_1a
#check Binary73.F1E6.scan35_1b
#check Binary73.F1E6.scan35_1c
#check Binary73.F1E6.scan35_1d
#check Binary73.F1E6.scan35_2a
#check Binary73.F1E6.scan35_2b
#check Binary73.F1E6.scan35_2c
#check Binary73.F1E6.scan35_2d
#check Binary73.F1E6.group35
#check Binary73.F1E6.scan36_1a
#check Binary73.F1E6.scan36_1b
#check Binary73.F1E6.scan36_1c
#check Binary73.F1E6.scan36_1d
#check Binary73.F1E6.scan36_2a
#check Binary73.F1E6.scan36_2b
#check Binary73.F1E6.scan36_2c
#check Binary73.F1E6.scan36_2d
#check Binary73.F1E6.group36
#check Binary73.F1E6.scan37_1a
#check Binary73.F1E6.scan37_1b
#check Binary73.F1E6.scan37_1c
#check Binary73.F1E6.scan37_1d
#check Binary73.F1E6.scan37_2a
#check Binary73.F1E6.scan37_2b
#check Binary73.F1E6.scan37_2c
#check Binary73.F1E6.scan37_2d
#check Binary73.F1E6.group37

#print axioms Binary73.F1E6.scan34_1a
#print axioms Binary73.F1E6.scan34_1b
#print axioms Binary73.F1E6.scan34_1c
#print axioms Binary73.F1E6.scan34_1d
#print axioms Binary73.F1E6.scan34_2a
#print axioms Binary73.F1E6.scan34_2b
#print axioms Binary73.F1E6.scan34_2c
#print axioms Binary73.F1E6.scan34_2d
#print axioms Binary73.F1E6.group34
#print axioms Binary73.F1E6.scan35_1a
#print axioms Binary73.F1E6.scan35_1b
#print axioms Binary73.F1E6.scan35_1c
#print axioms Binary73.F1E6.scan35_1d
#print axioms Binary73.F1E6.scan35_2a
#print axioms Binary73.F1E6.scan35_2b
#print axioms Binary73.F1E6.scan35_2c
#print axioms Binary73.F1E6.scan35_2d
#print axioms Binary73.F1E6.group35
#print axioms Binary73.F1E6.scan36_1a
#print axioms Binary73.F1E6.scan36_1b
#print axioms Binary73.F1E6.scan36_1c
#print axioms Binary73.F1E6.scan36_1d
#print axioms Binary73.F1E6.scan36_2a
#print axioms Binary73.F1E6.scan36_2b
#print axioms Binary73.F1E6.scan36_2c
#print axioms Binary73.F1E6.scan36_2d
#print axioms Binary73.F1E6.group36
#print axioms Binary73.F1E6.scan37_1a
#print axioms Binary73.F1E6.scan37_1b
#print axioms Binary73.F1E6.scan37_1c
#print axioms Binary73.F1E6.scan37_1d
#print axioms Binary73.F1E6.scan37_2a
#print axioms Binary73.F1E6.scan37_2b
#print axioms Binary73.F1E6.scan37_2c
#print axioms Binary73.F1E6.scan37_2d
#print axioms Binary73.F1E6.group37

end Binary73.F1E6
