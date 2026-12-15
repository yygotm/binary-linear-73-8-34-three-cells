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

theorem scan38_1a : groupOK es1a Binary73.F1E7.fs38 = true := by decide +kernel
theorem scan38_1b : groupOK es1b Binary73.F1E7.fs38 = true := by decide +kernel
theorem scan38_1c : groupOK es1c Binary73.F1E7.fs38 = true := by decide +kernel
theorem scan38_1d : groupOK es1d Binary73.F1E7.fs38 = true := by decide +kernel
theorem scan38_2a : groupOK es2a Binary73.F1E7.fs38 = true := by decide +kernel
theorem scan38_2b : groupOK es2b Binary73.F1E7.fs38 = true := by decide +kernel
theorem scan38_2c : groupOK es2c Binary73.F1E7.fs38 = true := by decide +kernel
theorem scan38_2d : groupOK es2d Binary73.F1E7.fs38 = true := by decide +kernel

theorem group38 : groupOK blocks.flatten Binary73.F1E7.fs38 = true :=
  join_blocks Binary73.F1E7.fs38 scan38_1a scan38_1b scan38_1c scan38_1d scan38_2a scan38_2b scan38_2c scan38_2d

theorem scan39_1a : groupOK es1a Binary73.F1E7.fs39 = true := by decide +kernel
theorem scan39_1b : groupOK es1b Binary73.F1E7.fs39 = true := by decide +kernel
theorem scan39_1c : groupOK es1c Binary73.F1E7.fs39 = true := by decide +kernel
theorem scan39_1d : groupOK es1d Binary73.F1E7.fs39 = true := by decide +kernel
theorem scan39_2a : groupOK es2a Binary73.F1E7.fs39 = true := by decide +kernel
theorem scan39_2b : groupOK es2b Binary73.F1E7.fs39 = true := by decide +kernel
theorem scan39_2c : groupOK es2c Binary73.F1E7.fs39 = true := by decide +kernel
theorem scan39_2d : groupOK es2d Binary73.F1E7.fs39 = true := by decide +kernel

theorem group39 : groupOK blocks.flatten Binary73.F1E7.fs39 = true :=
  join_blocks Binary73.F1E7.fs39 scan39_1a scan39_1b scan39_1c scan39_1d scan39_2a scan39_2b scan39_2c scan39_2d

theorem scan40_1a : groupOK es1a Binary73.F1E7.fs40 = true := by decide +kernel
theorem scan40_1b : groupOK es1b Binary73.F1E7.fs40 = true := by decide +kernel
theorem scan40_1c : groupOK es1c Binary73.F1E7.fs40 = true := by decide +kernel
theorem scan40_1d : groupOK es1d Binary73.F1E7.fs40 = true := by decide +kernel
theorem scan40_2a : groupOK es2a Binary73.F1E7.fs40 = true := by decide +kernel
theorem scan40_2b : groupOK es2b Binary73.F1E7.fs40 = true := by decide +kernel
theorem scan40_2c : groupOK es2c Binary73.F1E7.fs40 = true := by decide +kernel
theorem scan40_2d : groupOK es2d Binary73.F1E7.fs40 = true := by decide +kernel

theorem group40 : groupOK blocks.flatten Binary73.F1E7.fs40 = true :=
  join_blocks Binary73.F1E7.fs40 scan40_1a scan40_1b scan40_1c scan40_1d scan40_2a scan40_2b scan40_2c scan40_2d

theorem scan41_1a : groupOK es1a Binary73.F1E7.fs41 = true := by decide +kernel
theorem scan41_1b : groupOK es1b Binary73.F1E7.fs41 = true := by decide +kernel
theorem scan41_1c : groupOK es1c Binary73.F1E7.fs41 = true := by decide +kernel
theorem scan41_1d : groupOK es1d Binary73.F1E7.fs41 = true := by decide +kernel
theorem scan41_2a : groupOK es2a Binary73.F1E7.fs41 = true := by decide +kernel
theorem scan41_2b : groupOK es2b Binary73.F1E7.fs41 = true := by decide +kernel
theorem scan41_2c : groupOK es2c Binary73.F1E7.fs41 = true := by decide +kernel
theorem scan41_2d : groupOK es2d Binary73.F1E7.fs41 = true := by decide +kernel

theorem group41 : groupOK blocks.flatten Binary73.F1E7.fs41 = true :=
  join_blocks Binary73.F1E7.fs41 scan41_1a scan41_1b scan41_1c scan41_1d scan41_2a scan41_2b scan41_2c scan41_2d

#check Binary73.F1E6.scan38_1a
#check Binary73.F1E6.scan38_1b
#check Binary73.F1E6.scan38_1c
#check Binary73.F1E6.scan38_1d
#check Binary73.F1E6.scan38_2a
#check Binary73.F1E6.scan38_2b
#check Binary73.F1E6.scan38_2c
#check Binary73.F1E6.scan38_2d
#check Binary73.F1E6.group38
#check Binary73.F1E6.scan39_1a
#check Binary73.F1E6.scan39_1b
#check Binary73.F1E6.scan39_1c
#check Binary73.F1E6.scan39_1d
#check Binary73.F1E6.scan39_2a
#check Binary73.F1E6.scan39_2b
#check Binary73.F1E6.scan39_2c
#check Binary73.F1E6.scan39_2d
#check Binary73.F1E6.group39
#check Binary73.F1E6.scan40_1a
#check Binary73.F1E6.scan40_1b
#check Binary73.F1E6.scan40_1c
#check Binary73.F1E6.scan40_1d
#check Binary73.F1E6.scan40_2a
#check Binary73.F1E6.scan40_2b
#check Binary73.F1E6.scan40_2c
#check Binary73.F1E6.scan40_2d
#check Binary73.F1E6.group40
#check Binary73.F1E6.scan41_1a
#check Binary73.F1E6.scan41_1b
#check Binary73.F1E6.scan41_1c
#check Binary73.F1E6.scan41_1d
#check Binary73.F1E6.scan41_2a
#check Binary73.F1E6.scan41_2b
#check Binary73.F1E6.scan41_2c
#check Binary73.F1E6.scan41_2d
#check Binary73.F1E6.group41

#print axioms Binary73.F1E6.scan38_1a
#print axioms Binary73.F1E6.scan38_1b
#print axioms Binary73.F1E6.scan38_1c
#print axioms Binary73.F1E6.scan38_1d
#print axioms Binary73.F1E6.scan38_2a
#print axioms Binary73.F1E6.scan38_2b
#print axioms Binary73.F1E6.scan38_2c
#print axioms Binary73.F1E6.scan38_2d
#print axioms Binary73.F1E6.group38
#print axioms Binary73.F1E6.scan39_1a
#print axioms Binary73.F1E6.scan39_1b
#print axioms Binary73.F1E6.scan39_1c
#print axioms Binary73.F1E6.scan39_1d
#print axioms Binary73.F1E6.scan39_2a
#print axioms Binary73.F1E6.scan39_2b
#print axioms Binary73.F1E6.scan39_2c
#print axioms Binary73.F1E6.scan39_2d
#print axioms Binary73.F1E6.group39
#print axioms Binary73.F1E6.scan40_1a
#print axioms Binary73.F1E6.scan40_1b
#print axioms Binary73.F1E6.scan40_1c
#print axioms Binary73.F1E6.scan40_1d
#print axioms Binary73.F1E6.scan40_2a
#print axioms Binary73.F1E6.scan40_2b
#print axioms Binary73.F1E6.scan40_2c
#print axioms Binary73.F1E6.scan40_2d
#print axioms Binary73.F1E6.group40
#print axioms Binary73.F1E6.scan41_1a
#print axioms Binary73.F1E6.scan41_1b
#print axioms Binary73.F1E6.scan41_1c
#print axioms Binary73.F1E6.scan41_1d
#print axioms Binary73.F1E6.scan41_2a
#print axioms Binary73.F1E6.scan41_2b
#print axioms Binary73.F1E6.scan41_2c
#print axioms Binary73.F1E6.scan41_2d
#print axioms Binary73.F1E6.group41

end Binary73.F1E6
