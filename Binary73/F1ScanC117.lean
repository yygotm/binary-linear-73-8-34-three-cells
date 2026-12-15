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

theorem scan1_1a : groupOK es1a Binary73.F1E7.fs1 = true := by decide +kernel
theorem scan1_1b : groupOK es1b Binary73.F1E7.fs1 = true := by decide +kernel
theorem scan1_1c : groupOK es1c Binary73.F1E7.fs1 = true := by decide +kernel
theorem scan1_1d : groupOK es1d Binary73.F1E7.fs1 = true := by decide +kernel
theorem scan1_2a : groupOK es2a Binary73.F1E7.fs1 = true := by decide +kernel
theorem scan1_2b : groupOK es2b Binary73.F1E7.fs1 = true := by decide +kernel
theorem scan1_2c : groupOK es2c Binary73.F1E7.fs1 = true := by decide +kernel
theorem scan1_2d : groupOK es2d Binary73.F1E7.fs1 = true := by decide +kernel

theorem group1 : groupOK blocks.flatten Binary73.F1E7.fs1 = true :=
  join_blocks Binary73.F1E7.fs1 scan1_1a scan1_1b scan1_1c scan1_1d scan1_2a scan1_2b scan1_2c scan1_2d

theorem scan2_1a : groupOK es1a Binary73.F1E7.fs2 = true := by decide +kernel
theorem scan2_1b : groupOK es1b Binary73.F1E7.fs2 = true := by decide +kernel
theorem scan2_1c : groupOK es1c Binary73.F1E7.fs2 = true := by decide +kernel
theorem scan2_1d : groupOK es1d Binary73.F1E7.fs2 = true := by decide +kernel
theorem scan2_2a : groupOK es2a Binary73.F1E7.fs2 = true := by decide +kernel
theorem scan2_2b : groupOK es2b Binary73.F1E7.fs2 = true := by decide +kernel
theorem scan2_2c : groupOK es2c Binary73.F1E7.fs2 = true := by decide +kernel
theorem scan2_2d : groupOK es2d Binary73.F1E7.fs2 = true := by decide +kernel

theorem group2 : groupOK blocks.flatten Binary73.F1E7.fs2 = true :=
  join_blocks Binary73.F1E7.fs2 scan2_1a scan2_1b scan2_1c scan2_1d scan2_2a scan2_2b scan2_2c scan2_2d

theorem scan3_1a : groupOK es1a Binary73.F1E7.fs3 = true := by decide +kernel
theorem scan3_1b : groupOK es1b Binary73.F1E7.fs3 = true := by decide +kernel
theorem scan3_1c : groupOK es1c Binary73.F1E7.fs3 = true := by decide +kernel
theorem scan3_1d : groupOK es1d Binary73.F1E7.fs3 = true := by decide +kernel
theorem scan3_2a : groupOK es2a Binary73.F1E7.fs3 = true := by decide +kernel
theorem scan3_2b : groupOK es2b Binary73.F1E7.fs3 = true := by decide +kernel
theorem scan3_2c : groupOK es2c Binary73.F1E7.fs3 = true := by decide +kernel
theorem scan3_2d : groupOK es2d Binary73.F1E7.fs3 = true := by decide +kernel

theorem group3 : groupOK blocks.flatten Binary73.F1E7.fs3 = true :=
  join_blocks Binary73.F1E7.fs3 scan3_1a scan3_1b scan3_1c scan3_1d scan3_2a scan3_2b scan3_2c scan3_2d

theorem scan4_1a : groupOK es1a Binary73.F1E7.fs4 = true := by decide +kernel
theorem scan4_1b : groupOK es1b Binary73.F1E7.fs4 = true := by decide +kernel
theorem scan4_1c : groupOK es1c Binary73.F1E7.fs4 = true := by decide +kernel
theorem scan4_1d : groupOK es1d Binary73.F1E7.fs4 = true := by decide +kernel
theorem scan4_2a : groupOK es2a Binary73.F1E7.fs4 = true := by decide +kernel
theorem scan4_2b : groupOK es2b Binary73.F1E7.fs4 = true := by decide +kernel
theorem scan4_2c : groupOK es2c Binary73.F1E7.fs4 = true := by decide +kernel
theorem scan4_2d : groupOK es2d Binary73.F1E7.fs4 = true := by decide +kernel

theorem group4 : groupOK blocks.flatten Binary73.F1E7.fs4 = true :=
  join_blocks Binary73.F1E7.fs4 scan4_1a scan4_1b scan4_1c scan4_1d scan4_2a scan4_2b scan4_2c scan4_2d

#check Binary73.F1E6.scan1_1a
#check Binary73.F1E6.scan1_1b
#check Binary73.F1E6.scan1_1c
#check Binary73.F1E6.scan1_1d
#check Binary73.F1E6.scan1_2a
#check Binary73.F1E6.scan1_2b
#check Binary73.F1E6.scan1_2c
#check Binary73.F1E6.scan1_2d
#check Binary73.F1E6.group1
#check Binary73.F1E6.scan2_1a
#check Binary73.F1E6.scan2_1b
#check Binary73.F1E6.scan2_1c
#check Binary73.F1E6.scan2_1d
#check Binary73.F1E6.scan2_2a
#check Binary73.F1E6.scan2_2b
#check Binary73.F1E6.scan2_2c
#check Binary73.F1E6.scan2_2d
#check Binary73.F1E6.group2
#check Binary73.F1E6.scan3_1a
#check Binary73.F1E6.scan3_1b
#check Binary73.F1E6.scan3_1c
#check Binary73.F1E6.scan3_1d
#check Binary73.F1E6.scan3_2a
#check Binary73.F1E6.scan3_2b
#check Binary73.F1E6.scan3_2c
#check Binary73.F1E6.scan3_2d
#check Binary73.F1E6.group3
#check Binary73.F1E6.scan4_1a
#check Binary73.F1E6.scan4_1b
#check Binary73.F1E6.scan4_1c
#check Binary73.F1E6.scan4_1d
#check Binary73.F1E6.scan4_2a
#check Binary73.F1E6.scan4_2b
#check Binary73.F1E6.scan4_2c
#check Binary73.F1E6.scan4_2d
#check Binary73.F1E6.group4

#print axioms Binary73.F1E6.scan1_1a
#print axioms Binary73.F1E6.scan1_1b
#print axioms Binary73.F1E6.scan1_1c
#print axioms Binary73.F1E6.scan1_1d
#print axioms Binary73.F1E6.scan1_2a
#print axioms Binary73.F1E6.scan1_2b
#print axioms Binary73.F1E6.scan1_2c
#print axioms Binary73.F1E6.scan1_2d
#print axioms Binary73.F1E6.group1
#print axioms Binary73.F1E6.scan2_1a
#print axioms Binary73.F1E6.scan2_1b
#print axioms Binary73.F1E6.scan2_1c
#print axioms Binary73.F1E6.scan2_1d
#print axioms Binary73.F1E6.scan2_2a
#print axioms Binary73.F1E6.scan2_2b
#print axioms Binary73.F1E6.scan2_2c
#print axioms Binary73.F1E6.scan2_2d
#print axioms Binary73.F1E6.group2
#print axioms Binary73.F1E6.scan3_1a
#print axioms Binary73.F1E6.scan3_1b
#print axioms Binary73.F1E6.scan3_1c
#print axioms Binary73.F1E6.scan3_1d
#print axioms Binary73.F1E6.scan3_2a
#print axioms Binary73.F1E6.scan3_2b
#print axioms Binary73.F1E6.scan3_2c
#print axioms Binary73.F1E6.scan3_2d
#print axioms Binary73.F1E6.group3
#print axioms Binary73.F1E6.scan4_1a
#print axioms Binary73.F1E6.scan4_1b
#print axioms Binary73.F1E6.scan4_1c
#print axioms Binary73.F1E6.scan4_1d
#print axioms Binary73.F1E6.scan4_2a
#print axioms Binary73.F1E6.scan4_2b
#print axioms Binary73.F1E6.scan4_2c
#print axioms Binary73.F1E6.scan4_2d
#print axioms Binary73.F1E6.group4

end Binary73.F1E6
