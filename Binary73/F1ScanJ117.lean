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

theorem scan29_1a : groupOK es1a Binary73.F1E7.fs29 = true := by decide +kernel
theorem scan29_1b : groupOK es1b Binary73.F1E7.fs29 = true := by decide +kernel
theorem scan29_1c : groupOK es1c Binary73.F1E7.fs29 = true := by decide +kernel
theorem scan29_1d : groupOK es1d Binary73.F1E7.fs29 = true := by decide +kernel
theorem scan29_2a : groupOK es2a Binary73.F1E7.fs29 = true := by decide +kernel
theorem scan29_2b : groupOK es2b Binary73.F1E7.fs29 = true := by decide +kernel
theorem scan29_2c : groupOK es2c Binary73.F1E7.fs29 = true := by decide +kernel
theorem scan29_2d : groupOK es2d Binary73.F1E7.fs29 = true := by decide +kernel

theorem group29 : groupOK blocks.flatten Binary73.F1E7.fs29 = true :=
  join_blocks Binary73.F1E7.fs29 scan29_1a scan29_1b scan29_1c scan29_1d scan29_2a scan29_2b scan29_2c scan29_2d

theorem scan30_1a : groupOK es1a Binary73.F1E7.fs30 = true := by decide +kernel
theorem scan30_1b : groupOK es1b Binary73.F1E7.fs30 = true := by decide +kernel
theorem scan30_1c : groupOK es1c Binary73.F1E7.fs30 = true := by decide +kernel
theorem scan30_1d : groupOK es1d Binary73.F1E7.fs30 = true := by decide +kernel
theorem scan30_2a : groupOK es2a Binary73.F1E7.fs30 = true := by decide +kernel
theorem scan30_2b : groupOK es2b Binary73.F1E7.fs30 = true := by decide +kernel
theorem scan30_2c : groupOK es2c Binary73.F1E7.fs30 = true := by decide +kernel
theorem scan30_2d : groupOK es2d Binary73.F1E7.fs30 = true := by decide +kernel

theorem group30 : groupOK blocks.flatten Binary73.F1E7.fs30 = true :=
  join_blocks Binary73.F1E7.fs30 scan30_1a scan30_1b scan30_1c scan30_1d scan30_2a scan30_2b scan30_2c scan30_2d

theorem scan31_1a : groupOK es1a Binary73.F1E7.fs31 = true := by decide +kernel
theorem scan31_1b : groupOK es1b Binary73.F1E7.fs31 = true := by decide +kernel
theorem scan31_1c : groupOK es1c Binary73.F1E7.fs31 = true := by decide +kernel
theorem scan31_1d : groupOK es1d Binary73.F1E7.fs31 = true := by decide +kernel
theorem scan31_2a : groupOK es2a Binary73.F1E7.fs31 = true := by decide +kernel
theorem scan31_2b : groupOK es2b Binary73.F1E7.fs31 = true := by decide +kernel
theorem scan31_2c : groupOK es2c Binary73.F1E7.fs31 = true := by decide +kernel
theorem scan31_2d : groupOK es2d Binary73.F1E7.fs31 = true := by decide +kernel

theorem group31 : groupOK blocks.flatten Binary73.F1E7.fs31 = true :=
  join_blocks Binary73.F1E7.fs31 scan31_1a scan31_1b scan31_1c scan31_1d scan31_2a scan31_2b scan31_2c scan31_2d

theorem scan33_1a : groupOK es1a Binary73.F1E7.fs33 = true := by decide +kernel
theorem scan33_1b : groupOK es1b Binary73.F1E7.fs33 = true := by decide +kernel
theorem scan33_1c : groupOK es1c Binary73.F1E7.fs33 = true := by decide +kernel
theorem scan33_1d : groupOK es1d Binary73.F1E7.fs33 = true := by decide +kernel
theorem scan33_2a : groupOK es2a Binary73.F1E7.fs33 = true := by decide +kernel
theorem scan33_2b : groupOK es2b Binary73.F1E7.fs33 = true := by decide +kernel
theorem scan33_2c : groupOK es2c Binary73.F1E7.fs33 = true := by decide +kernel
theorem scan33_2d : groupOK es2d Binary73.F1E7.fs33 = true := by decide +kernel

theorem group33 : groupOK blocks.flatten Binary73.F1E7.fs33 = true :=
  join_blocks Binary73.F1E7.fs33 scan33_1a scan33_1b scan33_1c scan33_1d scan33_2a scan33_2b scan33_2c scan33_2d

#check Binary73.F1E6.scan29_1a
#check Binary73.F1E6.scan29_1b
#check Binary73.F1E6.scan29_1c
#check Binary73.F1E6.scan29_1d
#check Binary73.F1E6.scan29_2a
#check Binary73.F1E6.scan29_2b
#check Binary73.F1E6.scan29_2c
#check Binary73.F1E6.scan29_2d
#check Binary73.F1E6.group29
#check Binary73.F1E6.scan30_1a
#check Binary73.F1E6.scan30_1b
#check Binary73.F1E6.scan30_1c
#check Binary73.F1E6.scan30_1d
#check Binary73.F1E6.scan30_2a
#check Binary73.F1E6.scan30_2b
#check Binary73.F1E6.scan30_2c
#check Binary73.F1E6.scan30_2d
#check Binary73.F1E6.group30
#check Binary73.F1E6.scan31_1a
#check Binary73.F1E6.scan31_1b
#check Binary73.F1E6.scan31_1c
#check Binary73.F1E6.scan31_1d
#check Binary73.F1E6.scan31_2a
#check Binary73.F1E6.scan31_2b
#check Binary73.F1E6.scan31_2c
#check Binary73.F1E6.scan31_2d
#check Binary73.F1E6.group31
#check Binary73.F1E6.scan33_1a
#check Binary73.F1E6.scan33_1b
#check Binary73.F1E6.scan33_1c
#check Binary73.F1E6.scan33_1d
#check Binary73.F1E6.scan33_2a
#check Binary73.F1E6.scan33_2b
#check Binary73.F1E6.scan33_2c
#check Binary73.F1E6.scan33_2d
#check Binary73.F1E6.group33

#print axioms Binary73.F1E6.scan29_1a
#print axioms Binary73.F1E6.scan29_1b
#print axioms Binary73.F1E6.scan29_1c
#print axioms Binary73.F1E6.scan29_1d
#print axioms Binary73.F1E6.scan29_2a
#print axioms Binary73.F1E6.scan29_2b
#print axioms Binary73.F1E6.scan29_2c
#print axioms Binary73.F1E6.scan29_2d
#print axioms Binary73.F1E6.group29
#print axioms Binary73.F1E6.scan30_1a
#print axioms Binary73.F1E6.scan30_1b
#print axioms Binary73.F1E6.scan30_1c
#print axioms Binary73.F1E6.scan30_1d
#print axioms Binary73.F1E6.scan30_2a
#print axioms Binary73.F1E6.scan30_2b
#print axioms Binary73.F1E6.scan30_2c
#print axioms Binary73.F1E6.scan30_2d
#print axioms Binary73.F1E6.group30
#print axioms Binary73.F1E6.scan31_1a
#print axioms Binary73.F1E6.scan31_1b
#print axioms Binary73.F1E6.scan31_1c
#print axioms Binary73.F1E6.scan31_1d
#print axioms Binary73.F1E6.scan31_2a
#print axioms Binary73.F1E6.scan31_2b
#print axioms Binary73.F1E6.scan31_2c
#print axioms Binary73.F1E6.scan31_2d
#print axioms Binary73.F1E6.group31
#print axioms Binary73.F1E6.scan33_1a
#print axioms Binary73.F1E6.scan33_1b
#print axioms Binary73.F1E6.scan33_1c
#print axioms Binary73.F1E6.scan33_1d
#print axioms Binary73.F1E6.scan33_2a
#print axioms Binary73.F1E6.scan33_2b
#print axioms Binary73.F1E6.scan33_2c
#print axioms Binary73.F1E6.scan33_2d
#print axioms Binary73.F1E6.group33

end Binary73.F1E6
