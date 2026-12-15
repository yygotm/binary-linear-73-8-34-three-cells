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

theorem scan46_1a : groupOK es1a Binary73.F1E7.fs46 = true := by decide +kernel
theorem scan46_1b : groupOK es1b Binary73.F1E7.fs46 = true := by decide +kernel
theorem scan46_1c : groupOK es1c Binary73.F1E7.fs46 = true := by decide +kernel
theorem scan46_1d : groupOK es1d Binary73.F1E7.fs46 = true := by decide +kernel
theorem scan46_2a : groupOK es2a Binary73.F1E7.fs46 = true := by decide +kernel
theorem scan46_2b : groupOK es2b Binary73.F1E7.fs46 = true := by decide +kernel
theorem scan46_2c : groupOK es2c Binary73.F1E7.fs46 = true := by decide +kernel
theorem scan46_2d : groupOK es2d Binary73.F1E7.fs46 = true := by decide +kernel

theorem group46 : groupOK blocks.flatten Binary73.F1E7.fs46 = true :=
  join_blocks Binary73.F1E7.fs46 scan46_1a scan46_1b scan46_1c scan46_1d scan46_2a scan46_2b scan46_2c scan46_2d

theorem scan47_1a : groupOK es1a Binary73.F1E7.fs47 = true := by decide +kernel
theorem scan47_1b : groupOK es1b Binary73.F1E7.fs47 = true := by decide +kernel
theorem scan47_1c : groupOK es1c Binary73.F1E7.fs47 = true := by decide +kernel
theorem scan47_1d : groupOK es1d Binary73.F1E7.fs47 = true := by decide +kernel
theorem scan47_2a : groupOK es2a Binary73.F1E7.fs47 = true := by decide +kernel
theorem scan47_2b : groupOK es2b Binary73.F1E7.fs47 = true := by decide +kernel
theorem scan47_2c : groupOK es2c Binary73.F1E7.fs47 = true := by decide +kernel
theorem scan47_2d : groupOK es2d Binary73.F1E7.fs47 = true := by decide +kernel

theorem group47 : groupOK blocks.flatten Binary73.F1E7.fs47 = true :=
  join_blocks Binary73.F1E7.fs47 scan47_1a scan47_1b scan47_1c scan47_1d scan47_2a scan47_2b scan47_2c scan47_2d

theorem scan48_1a : groupOK es1a Binary73.F1E7.fs48 = true := by decide +kernel
theorem scan48_1b : groupOK es1b Binary73.F1E7.fs48 = true := by decide +kernel
theorem scan48_1c : groupOK es1c Binary73.F1E7.fs48 = true := by decide +kernel
theorem scan48_1d : groupOK es1d Binary73.F1E7.fs48 = true := by decide +kernel
theorem scan48_2a : groupOK es2a Binary73.F1E7.fs48 = true := by decide +kernel
theorem scan48_2b : groupOK es2b Binary73.F1E7.fs48 = true := by decide +kernel
theorem scan48_2c : groupOK es2c Binary73.F1E7.fs48 = true := by decide +kernel
theorem scan48_2d : groupOK es2d Binary73.F1E7.fs48 = true := by decide +kernel

theorem group48 : groupOK blocks.flatten Binary73.F1E7.fs48 = true :=
  join_blocks Binary73.F1E7.fs48 scan48_1a scan48_1b scan48_1c scan48_1d scan48_2a scan48_2b scan48_2c scan48_2d

theorem scan49_1a : groupOK es1a Binary73.F1E7.fs49 = true := by decide +kernel
theorem scan49_1b : groupOK es1b Binary73.F1E7.fs49 = true := by decide +kernel
theorem scan49_1c : groupOK es1c Binary73.F1E7.fs49 = true := by decide +kernel
theorem scan49_1d : groupOK es1d Binary73.F1E7.fs49 = true := by decide +kernel
theorem scan49_2a : groupOK es2a Binary73.F1E7.fs49 = true := by decide +kernel
theorem scan49_2b : groupOK es2b Binary73.F1E7.fs49 = true := by decide +kernel
theorem scan49_2c : groupOK es2c Binary73.F1E7.fs49 = true := by decide +kernel
theorem scan49_2d : groupOK es2d Binary73.F1E7.fs49 = true := by decide +kernel

theorem group49 : groupOK blocks.flatten Binary73.F1E7.fs49 = true :=
  join_blocks Binary73.F1E7.fs49 scan49_1a scan49_1b scan49_1c scan49_1d scan49_2a scan49_2b scan49_2c scan49_2d

#check Binary73.F1E6.scan46_1a
#check Binary73.F1E6.scan46_1b
#check Binary73.F1E6.scan46_1c
#check Binary73.F1E6.scan46_1d
#check Binary73.F1E6.scan46_2a
#check Binary73.F1E6.scan46_2b
#check Binary73.F1E6.scan46_2c
#check Binary73.F1E6.scan46_2d
#check Binary73.F1E6.group46
#check Binary73.F1E6.scan47_1a
#check Binary73.F1E6.scan47_1b
#check Binary73.F1E6.scan47_1c
#check Binary73.F1E6.scan47_1d
#check Binary73.F1E6.scan47_2a
#check Binary73.F1E6.scan47_2b
#check Binary73.F1E6.scan47_2c
#check Binary73.F1E6.scan47_2d
#check Binary73.F1E6.group47
#check Binary73.F1E6.scan48_1a
#check Binary73.F1E6.scan48_1b
#check Binary73.F1E6.scan48_1c
#check Binary73.F1E6.scan48_1d
#check Binary73.F1E6.scan48_2a
#check Binary73.F1E6.scan48_2b
#check Binary73.F1E6.scan48_2c
#check Binary73.F1E6.scan48_2d
#check Binary73.F1E6.group48
#check Binary73.F1E6.scan49_1a
#check Binary73.F1E6.scan49_1b
#check Binary73.F1E6.scan49_1c
#check Binary73.F1E6.scan49_1d
#check Binary73.F1E6.scan49_2a
#check Binary73.F1E6.scan49_2b
#check Binary73.F1E6.scan49_2c
#check Binary73.F1E6.scan49_2d
#check Binary73.F1E6.group49

#print axioms Binary73.F1E6.scan46_1a
#print axioms Binary73.F1E6.scan46_1b
#print axioms Binary73.F1E6.scan46_1c
#print axioms Binary73.F1E6.scan46_1d
#print axioms Binary73.F1E6.scan46_2a
#print axioms Binary73.F1E6.scan46_2b
#print axioms Binary73.F1E6.scan46_2c
#print axioms Binary73.F1E6.scan46_2d
#print axioms Binary73.F1E6.group46
#print axioms Binary73.F1E6.scan47_1a
#print axioms Binary73.F1E6.scan47_1b
#print axioms Binary73.F1E6.scan47_1c
#print axioms Binary73.F1E6.scan47_1d
#print axioms Binary73.F1E6.scan47_2a
#print axioms Binary73.F1E6.scan47_2b
#print axioms Binary73.F1E6.scan47_2c
#print axioms Binary73.F1E6.scan47_2d
#print axioms Binary73.F1E6.group47
#print axioms Binary73.F1E6.scan48_1a
#print axioms Binary73.F1E6.scan48_1b
#print axioms Binary73.F1E6.scan48_1c
#print axioms Binary73.F1E6.scan48_1d
#print axioms Binary73.F1E6.scan48_2a
#print axioms Binary73.F1E6.scan48_2b
#print axioms Binary73.F1E6.scan48_2c
#print axioms Binary73.F1E6.scan48_2d
#print axioms Binary73.F1E6.group48
#print axioms Binary73.F1E6.scan49_1a
#print axioms Binary73.F1E6.scan49_1b
#print axioms Binary73.F1E6.scan49_1c
#print axioms Binary73.F1E6.scan49_1d
#print axioms Binary73.F1E6.scan49_2a
#print axioms Binary73.F1E6.scan49_2b
#print axioms Binary73.F1E6.scan49_2c
#print axioms Binary73.F1E6.scan49_2d
#print axioms Binary73.F1E6.group49

end Binary73.F1E6
