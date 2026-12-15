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

theorem scan25_1a : groupOK es1a Binary73.F1E7.fs25 = true := by decide +kernel
theorem scan25_1b : groupOK es1b Binary73.F1E7.fs25 = true := by decide +kernel
theorem scan25_1c : groupOK es1c Binary73.F1E7.fs25 = true := by decide +kernel
theorem scan25_1d : groupOK es1d Binary73.F1E7.fs25 = true := by decide +kernel
theorem scan25_2a : groupOK es2a Binary73.F1E7.fs25 = true := by decide +kernel
theorem scan25_2b : groupOK es2b Binary73.F1E7.fs25 = true := by decide +kernel
theorem scan25_2c : groupOK es2c Binary73.F1E7.fs25 = true := by decide +kernel
theorem scan25_2d : groupOK es2d Binary73.F1E7.fs25 = true := by decide +kernel

theorem group25 : groupOK blocks.flatten Binary73.F1E7.fs25 = true :=
  join_blocks Binary73.F1E7.fs25 scan25_1a scan25_1b scan25_1c scan25_1d scan25_2a scan25_2b scan25_2c scan25_2d

theorem scan26_1a : groupOK es1a Binary73.F1E7.fs26 = true := by decide +kernel
theorem scan26_1b : groupOK es1b Binary73.F1E7.fs26 = true := by decide +kernel
theorem scan26_1c : groupOK es1c Binary73.F1E7.fs26 = true := by decide +kernel
theorem scan26_1d : groupOK es1d Binary73.F1E7.fs26 = true := by decide +kernel
theorem scan26_2a : groupOK es2a Binary73.F1E7.fs26 = true := by decide +kernel
theorem scan26_2b : groupOK es2b Binary73.F1E7.fs26 = true := by decide +kernel
theorem scan26_2c : groupOK es2c Binary73.F1E7.fs26 = true := by decide +kernel
theorem scan26_2d : groupOK es2d Binary73.F1E7.fs26 = true := by decide +kernel

theorem group26 : groupOK blocks.flatten Binary73.F1E7.fs26 = true :=
  join_blocks Binary73.F1E7.fs26 scan26_1a scan26_1b scan26_1c scan26_1d scan26_2a scan26_2b scan26_2c scan26_2d

theorem scan27_1a : groupOK es1a Binary73.F1E7.fs27 = true := by decide +kernel
theorem scan27_1b : groupOK es1b Binary73.F1E7.fs27 = true := by decide +kernel
theorem scan27_1c : groupOK es1c Binary73.F1E7.fs27 = true := by decide +kernel
theorem scan27_1d : groupOK es1d Binary73.F1E7.fs27 = true := by decide +kernel
theorem scan27_2a : groupOK es2a Binary73.F1E7.fs27 = true := by decide +kernel
theorem scan27_2b : groupOK es2b Binary73.F1E7.fs27 = true := by decide +kernel
theorem scan27_2c : groupOK es2c Binary73.F1E7.fs27 = true := by decide +kernel
theorem scan27_2d : groupOK es2d Binary73.F1E7.fs27 = true := by decide +kernel

theorem group27 : groupOK blocks.flatten Binary73.F1E7.fs27 = true :=
  join_blocks Binary73.F1E7.fs27 scan27_1a scan27_1b scan27_1c scan27_1d scan27_2a scan27_2b scan27_2c scan27_2d

theorem scan28_1a : groupOK es1a Binary73.F1E7.fs28 = true := by decide +kernel
theorem scan28_1b : groupOK es1b Binary73.F1E7.fs28 = true := by decide +kernel
theorem scan28_1c : groupOK es1c Binary73.F1E7.fs28 = true := by decide +kernel
theorem scan28_1d : groupOK es1d Binary73.F1E7.fs28 = true := by decide +kernel
theorem scan28_2a : groupOK es2a Binary73.F1E7.fs28 = true := by decide +kernel
theorem scan28_2b : groupOK es2b Binary73.F1E7.fs28 = true := by decide +kernel
theorem scan28_2c : groupOK es2c Binary73.F1E7.fs28 = true := by decide +kernel
theorem scan28_2d : groupOK es2d Binary73.F1E7.fs28 = true := by decide +kernel

theorem group28 : groupOK blocks.flatten Binary73.F1E7.fs28 = true :=
  join_blocks Binary73.F1E7.fs28 scan28_1a scan28_1b scan28_1c scan28_1d scan28_2a scan28_2b scan28_2c scan28_2d

#check Binary73.F1E6.scan25_1a
#check Binary73.F1E6.scan25_1b
#check Binary73.F1E6.scan25_1c
#check Binary73.F1E6.scan25_1d
#check Binary73.F1E6.scan25_2a
#check Binary73.F1E6.scan25_2b
#check Binary73.F1E6.scan25_2c
#check Binary73.F1E6.scan25_2d
#check Binary73.F1E6.group25
#check Binary73.F1E6.scan26_1a
#check Binary73.F1E6.scan26_1b
#check Binary73.F1E6.scan26_1c
#check Binary73.F1E6.scan26_1d
#check Binary73.F1E6.scan26_2a
#check Binary73.F1E6.scan26_2b
#check Binary73.F1E6.scan26_2c
#check Binary73.F1E6.scan26_2d
#check Binary73.F1E6.group26
#check Binary73.F1E6.scan27_1a
#check Binary73.F1E6.scan27_1b
#check Binary73.F1E6.scan27_1c
#check Binary73.F1E6.scan27_1d
#check Binary73.F1E6.scan27_2a
#check Binary73.F1E6.scan27_2b
#check Binary73.F1E6.scan27_2c
#check Binary73.F1E6.scan27_2d
#check Binary73.F1E6.group27
#check Binary73.F1E6.scan28_1a
#check Binary73.F1E6.scan28_1b
#check Binary73.F1E6.scan28_1c
#check Binary73.F1E6.scan28_1d
#check Binary73.F1E6.scan28_2a
#check Binary73.F1E6.scan28_2b
#check Binary73.F1E6.scan28_2c
#check Binary73.F1E6.scan28_2d
#check Binary73.F1E6.group28

#print axioms Binary73.F1E6.scan25_1a
#print axioms Binary73.F1E6.scan25_1b
#print axioms Binary73.F1E6.scan25_1c
#print axioms Binary73.F1E6.scan25_1d
#print axioms Binary73.F1E6.scan25_2a
#print axioms Binary73.F1E6.scan25_2b
#print axioms Binary73.F1E6.scan25_2c
#print axioms Binary73.F1E6.scan25_2d
#print axioms Binary73.F1E6.group25
#print axioms Binary73.F1E6.scan26_1a
#print axioms Binary73.F1E6.scan26_1b
#print axioms Binary73.F1E6.scan26_1c
#print axioms Binary73.F1E6.scan26_1d
#print axioms Binary73.F1E6.scan26_2a
#print axioms Binary73.F1E6.scan26_2b
#print axioms Binary73.F1E6.scan26_2c
#print axioms Binary73.F1E6.scan26_2d
#print axioms Binary73.F1E6.group26
#print axioms Binary73.F1E6.scan27_1a
#print axioms Binary73.F1E6.scan27_1b
#print axioms Binary73.F1E6.scan27_1c
#print axioms Binary73.F1E6.scan27_1d
#print axioms Binary73.F1E6.scan27_2a
#print axioms Binary73.F1E6.scan27_2b
#print axioms Binary73.F1E6.scan27_2c
#print axioms Binary73.F1E6.scan27_2d
#print axioms Binary73.F1E6.group27
#print axioms Binary73.F1E6.scan28_1a
#print axioms Binary73.F1E6.scan28_1b
#print axioms Binary73.F1E6.scan28_1c
#print axioms Binary73.F1E6.scan28_1d
#print axioms Binary73.F1E6.scan28_2a
#print axioms Binary73.F1E6.scan28_2b
#print axioms Binary73.F1E6.scan28_2c
#print axioms Binary73.F1E6.scan28_2d
#print axioms Binary73.F1E6.group28

end Binary73.F1E6
