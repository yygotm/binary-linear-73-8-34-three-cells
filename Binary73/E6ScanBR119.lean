import Binary73.E6Check119
import Binary73.E6ETable119
import Binary73.E5Bands118
import Binary73.F1Tables113
import Binary73.E5TableB118
import Binary73.E6TableA119
import Binary73.E6TableB119
import Binary73.E6TableC119
import Binary73.E6TableD119
import Binary73.E6TableE119
import Binary73.E6TableF119
import Binary73.E6TableG119
import Binary73.E6TableH119

namespace Binary73.E6T2
set_option maxHeartbeats 45000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem scan1_7_1a : groupOK es1a Binary73.E5T3.fs1_7 = true := by decide +kernel
theorem scan1_7_1b : groupOK es1b Binary73.E5T3.fs1_7 = true := by decide +kernel
theorem scan1_7_1c : groupOK es1c Binary73.E5T3.fs1_7 = true := by decide +kernel
theorem scan1_7_1d : groupOK es1d Binary73.E5T3.fs1_7 = true := by decide +kernel
theorem scan1_7_2a : groupOK es2a Binary73.E5T3.fs1_7 = true := by decide +kernel
theorem scan1_7_2b : groupOK es2b Binary73.E5T3.fs1_7 = true := by decide +kernel
theorem scan1_7_2c : groupOK es2c Binary73.E5T3.fs1_7 = true := by decide +kernel
theorem scan1_7_2d : groupOK es2d Binary73.E5T3.fs1_7 = true := by decide +kernel

theorem group1_7 : groupOK blocks.flatten Binary73.E5T3.fs1_7 = true :=
  join_blocks Binary73.E5T3.fs1_7 scan1_7_1a scan1_7_1b scan1_7_1c scan1_7_1d scan1_7_2a scan1_7_2b scan1_7_2c scan1_7_2d

theorem scan1_8_1a : groupOK es1a Binary73.E5T3.fs1_8 = true := by decide +kernel
theorem scan1_8_1b : groupOK es1b Binary73.E5T3.fs1_8 = true := by decide +kernel
theorem scan1_8_1c : groupOK es1c Binary73.E5T3.fs1_8 = true := by decide +kernel
theorem scan1_8_1d : groupOK es1d Binary73.E5T3.fs1_8 = true := by decide +kernel
theorem scan1_8_2a : groupOK es2a Binary73.E5T3.fs1_8 = true := by decide +kernel
theorem scan1_8_2b : groupOK es2b Binary73.E5T3.fs1_8 = true := by decide +kernel
theorem scan1_8_2c : groupOK es2c Binary73.E5T3.fs1_8 = true := by decide +kernel
theorem scan1_8_2d : groupOK es2d Binary73.E5T3.fs1_8 = true := by decide +kernel

theorem group1_8 : groupOK blocks.flatten Binary73.E5T3.fs1_8 = true :=
  join_blocks Binary73.E5T3.fs1_8 scan1_8_1a scan1_8_1b scan1_8_1c scan1_8_1d scan1_8_2a scan1_8_2b scan1_8_2c scan1_8_2d

theorem scan1_9_1a : groupOK es1a Binary73.E5T3.fs1_9 = true := by decide +kernel
theorem scan1_9_1b : groupOK es1b Binary73.E5T3.fs1_9 = true := by decide +kernel
theorem scan1_9_1c : groupOK es1c Binary73.E5T3.fs1_9 = true := by decide +kernel
theorem scan1_9_1d : groupOK es1d Binary73.E5T3.fs1_9 = true := by decide +kernel
theorem scan1_9_2a : groupOK es2a Binary73.E5T3.fs1_9 = true := by decide +kernel
theorem scan1_9_2b : groupOK es2b Binary73.E5T3.fs1_9 = true := by decide +kernel
theorem scan1_9_2c : groupOK es2c Binary73.E5T3.fs1_9 = true := by decide +kernel
theorem scan1_9_2d : groupOK es2d Binary73.E5T3.fs1_9 = true := by decide +kernel

theorem group1_9 : groupOK blocks.flatten Binary73.E5T3.fs1_9 = true :=
  join_blocks Binary73.E5T3.fs1_9 scan1_9_1a scan1_9_1b scan1_9_1c scan1_9_1d scan1_9_2a scan1_9_2b scan1_9_2c scan1_9_2d

theorem scan1_10_1a : groupOK es1a Binary73.E5T3.fs1_10 = true := by decide +kernel
theorem scan1_10_1b : groupOK es1b Binary73.E5T3.fs1_10 = true := by decide +kernel
theorem scan1_10_1c : groupOK es1c Binary73.E5T3.fs1_10 = true := by decide +kernel
theorem scan1_10_1d : groupOK es1d Binary73.E5T3.fs1_10 = true := by decide +kernel
theorem scan1_10_2a : groupOK es2a Binary73.E5T3.fs1_10 = true := by decide +kernel
theorem scan1_10_2b : groupOK es2b Binary73.E5T3.fs1_10 = true := by decide +kernel
theorem scan1_10_2c : groupOK es2c Binary73.E5T3.fs1_10 = true := by decide +kernel
theorem scan1_10_2d : groupOK es2d Binary73.E5T3.fs1_10 = true := by decide +kernel

theorem group1_10 : groupOK blocks.flatten Binary73.E5T3.fs1_10 = true :=
  join_blocks Binary73.E5T3.fs1_10 scan1_10_1a scan1_10_1b scan1_10_1c scan1_10_1d scan1_10_2a scan1_10_2b scan1_10_2c scan1_10_2d

theorem scan1_11_1a : groupOK es1a Binary73.E5T3.fs1_11 = true := by decide +kernel
theorem scan1_11_1b : groupOK es1b Binary73.E5T3.fs1_11 = true := by decide +kernel
theorem scan1_11_1c : groupOK es1c Binary73.E5T3.fs1_11 = true := by decide +kernel
theorem scan1_11_1d : groupOK es1d Binary73.E5T3.fs1_11 = true := by decide +kernel
theorem scan1_11_2a : groupOK es2a Binary73.E5T3.fs1_11 = true := by decide +kernel
theorem scan1_11_2b : groupOK es2b Binary73.E5T3.fs1_11 = true := by decide +kernel
theorem scan1_11_2c : groupOK es2c Binary73.E5T3.fs1_11 = true := by decide +kernel
theorem scan1_11_2d : groupOK es2d Binary73.E5T3.fs1_11 = true := by decide +kernel

theorem group1_11 : groupOK blocks.flatten Binary73.E5T3.fs1_11 = true :=
  join_blocks Binary73.E5T3.fs1_11 scan1_11_1a scan1_11_1b scan1_11_1c scan1_11_1d scan1_11_2a scan1_11_2b scan1_11_2c scan1_11_2d

theorem scan1_12_1a : groupOK es1a Binary73.E5T3.fs1_12 = true := by decide +kernel
theorem scan1_12_1b : groupOK es1b Binary73.E5T3.fs1_12 = true := by decide +kernel
theorem scan1_12_1c : groupOK es1c Binary73.E5T3.fs1_12 = true := by decide +kernel
theorem scan1_12_1d : groupOK es1d Binary73.E5T3.fs1_12 = true := by decide +kernel
theorem scan1_12_2a : groupOK es2a Binary73.E5T3.fs1_12 = true := by decide +kernel
theorem scan1_12_2b : groupOK es2b Binary73.E5T3.fs1_12 = true := by decide +kernel
theorem scan1_12_2c : groupOK es2c Binary73.E5T3.fs1_12 = true := by decide +kernel
theorem scan1_12_2d : groupOK es2d Binary73.E5T3.fs1_12 = true := by decide +kernel

theorem group1_12 : groupOK blocks.flatten Binary73.E5T3.fs1_12 = true :=
  join_blocks Binary73.E5T3.fs1_12 scan1_12_1a scan1_12_1b scan1_12_1c scan1_12_1d scan1_12_2a scan1_12_2b scan1_12_2c scan1_12_2d

#check Binary73.E6T2.scan1_7_1a
#check Binary73.E6T2.scan1_7_1b
#check Binary73.E6T2.scan1_7_1c
#check Binary73.E6T2.scan1_7_1d
#check Binary73.E6T2.scan1_7_2a
#check Binary73.E6T2.scan1_7_2b
#check Binary73.E6T2.scan1_7_2c
#check Binary73.E6T2.scan1_7_2d
#check Binary73.E6T2.group1_7
#check Binary73.E6T2.scan1_8_1a
#check Binary73.E6T2.scan1_8_1b
#check Binary73.E6T2.scan1_8_1c
#check Binary73.E6T2.scan1_8_1d
#check Binary73.E6T2.scan1_8_2a
#check Binary73.E6T2.scan1_8_2b
#check Binary73.E6T2.scan1_8_2c
#check Binary73.E6T2.scan1_8_2d
#check Binary73.E6T2.group1_8
#check Binary73.E6T2.scan1_9_1a
#check Binary73.E6T2.scan1_9_1b
#check Binary73.E6T2.scan1_9_1c
#check Binary73.E6T2.scan1_9_1d
#check Binary73.E6T2.scan1_9_2a
#check Binary73.E6T2.scan1_9_2b
#check Binary73.E6T2.scan1_9_2c
#check Binary73.E6T2.scan1_9_2d
#check Binary73.E6T2.group1_9
#check Binary73.E6T2.scan1_10_1a
#check Binary73.E6T2.scan1_10_1b
#check Binary73.E6T2.scan1_10_1c
#check Binary73.E6T2.scan1_10_1d
#check Binary73.E6T2.scan1_10_2a
#check Binary73.E6T2.scan1_10_2b
#check Binary73.E6T2.scan1_10_2c
#check Binary73.E6T2.scan1_10_2d
#check Binary73.E6T2.group1_10
#check Binary73.E6T2.scan1_11_1a
#check Binary73.E6T2.scan1_11_1b
#check Binary73.E6T2.scan1_11_1c
#check Binary73.E6T2.scan1_11_1d
#check Binary73.E6T2.scan1_11_2a
#check Binary73.E6T2.scan1_11_2b
#check Binary73.E6T2.scan1_11_2c
#check Binary73.E6T2.scan1_11_2d
#check Binary73.E6T2.group1_11
#check Binary73.E6T2.scan1_12_1a
#check Binary73.E6T2.scan1_12_1b
#check Binary73.E6T2.scan1_12_1c
#check Binary73.E6T2.scan1_12_1d
#check Binary73.E6T2.scan1_12_2a
#check Binary73.E6T2.scan1_12_2b
#check Binary73.E6T2.scan1_12_2c
#check Binary73.E6T2.scan1_12_2d
#check Binary73.E6T2.group1_12

#print axioms Binary73.E6T2.scan1_7_1a
#print axioms Binary73.E6T2.scan1_7_1b
#print axioms Binary73.E6T2.scan1_7_1c
#print axioms Binary73.E6T2.scan1_7_1d
#print axioms Binary73.E6T2.scan1_7_2a
#print axioms Binary73.E6T2.scan1_7_2b
#print axioms Binary73.E6T2.scan1_7_2c
#print axioms Binary73.E6T2.scan1_7_2d
#print axioms Binary73.E6T2.group1_7
#print axioms Binary73.E6T2.scan1_8_1a
#print axioms Binary73.E6T2.scan1_8_1b
#print axioms Binary73.E6T2.scan1_8_1c
#print axioms Binary73.E6T2.scan1_8_1d
#print axioms Binary73.E6T2.scan1_8_2a
#print axioms Binary73.E6T2.scan1_8_2b
#print axioms Binary73.E6T2.scan1_8_2c
#print axioms Binary73.E6T2.scan1_8_2d
#print axioms Binary73.E6T2.group1_8
#print axioms Binary73.E6T2.scan1_9_1a
#print axioms Binary73.E6T2.scan1_9_1b
#print axioms Binary73.E6T2.scan1_9_1c
#print axioms Binary73.E6T2.scan1_9_1d
#print axioms Binary73.E6T2.scan1_9_2a
#print axioms Binary73.E6T2.scan1_9_2b
#print axioms Binary73.E6T2.scan1_9_2c
#print axioms Binary73.E6T2.scan1_9_2d
#print axioms Binary73.E6T2.group1_9
#print axioms Binary73.E6T2.scan1_10_1a
#print axioms Binary73.E6T2.scan1_10_1b
#print axioms Binary73.E6T2.scan1_10_1c
#print axioms Binary73.E6T2.scan1_10_1d
#print axioms Binary73.E6T2.scan1_10_2a
#print axioms Binary73.E6T2.scan1_10_2b
#print axioms Binary73.E6T2.scan1_10_2c
#print axioms Binary73.E6T2.scan1_10_2d
#print axioms Binary73.E6T2.group1_10
#print axioms Binary73.E6T2.scan1_11_1a
#print axioms Binary73.E6T2.scan1_11_1b
#print axioms Binary73.E6T2.scan1_11_1c
#print axioms Binary73.E6T2.scan1_11_1d
#print axioms Binary73.E6T2.scan1_11_2a
#print axioms Binary73.E6T2.scan1_11_2b
#print axioms Binary73.E6T2.scan1_11_2c
#print axioms Binary73.E6T2.scan1_11_2d
#print axioms Binary73.E6T2.group1_11
#print axioms Binary73.E6T2.scan1_12_1a
#print axioms Binary73.E6T2.scan1_12_1b
#print axioms Binary73.E6T2.scan1_12_1c
#print axioms Binary73.E6T2.scan1_12_1d
#print axioms Binary73.E6T2.scan1_12_2a
#print axioms Binary73.E6T2.scan1_12_2b
#print axioms Binary73.E6T2.scan1_12_2c
#print axioms Binary73.E6T2.scan1_12_2d
#print axioms Binary73.E6T2.group1_12

end Binary73.E6T2
