import Binary73.E6Check119
import Binary73.E6ETable119
import Binary73.E5Bands118
import Binary73.F1Tables113
import Binary73.E5TableH118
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

theorem scan7_7_1a : groupOK es1a Binary73.E5T3.fs7_7 = true := by decide +kernel
theorem scan7_7_1b : groupOK es1b Binary73.E5T3.fs7_7 = true := by decide +kernel
theorem scan7_7_1c : groupOK es1c Binary73.E5T3.fs7_7 = true := by decide +kernel
theorem scan7_7_1d : groupOK es1d Binary73.E5T3.fs7_7 = true := by decide +kernel
theorem scan7_7_2a : groupOK es2a Binary73.E5T3.fs7_7 = true := by decide +kernel
theorem scan7_7_2b : groupOK es2b Binary73.E5T3.fs7_7 = true := by decide +kernel
theorem scan7_7_2c : groupOK es2c Binary73.E5T3.fs7_7 = true := by decide +kernel
theorem scan7_7_2d : groupOK es2d Binary73.E5T3.fs7_7 = true := by decide +kernel

theorem group7_7 : groupOK blocks.flatten Binary73.E5T3.fs7_7 = true :=
  join_blocks Binary73.E5T3.fs7_7 scan7_7_1a scan7_7_1b scan7_7_1c scan7_7_1d scan7_7_2a scan7_7_2b scan7_7_2c scan7_7_2d

theorem scan7_8_1a : groupOK es1a Binary73.E5T3.fs7_8 = true := by decide +kernel
theorem scan7_8_1b : groupOK es1b Binary73.E5T3.fs7_8 = true := by decide +kernel
theorem scan7_8_1c : groupOK es1c Binary73.E5T3.fs7_8 = true := by decide +kernel
theorem scan7_8_1d : groupOK es1d Binary73.E5T3.fs7_8 = true := by decide +kernel
theorem scan7_8_2a : groupOK es2a Binary73.E5T3.fs7_8 = true := by decide +kernel
theorem scan7_8_2b : groupOK es2b Binary73.E5T3.fs7_8 = true := by decide +kernel
theorem scan7_8_2c : groupOK es2c Binary73.E5T3.fs7_8 = true := by decide +kernel
theorem scan7_8_2d : groupOK es2d Binary73.E5T3.fs7_8 = true := by decide +kernel

theorem group7_8 : groupOK blocks.flatten Binary73.E5T3.fs7_8 = true :=
  join_blocks Binary73.E5T3.fs7_8 scan7_8_1a scan7_8_1b scan7_8_1c scan7_8_1d scan7_8_2a scan7_8_2b scan7_8_2c scan7_8_2d

theorem scan7_9_1a : groupOK es1a Binary73.E5T3.fs7_9 = true := by decide +kernel
theorem scan7_9_1b : groupOK es1b Binary73.E5T3.fs7_9 = true := by decide +kernel
theorem scan7_9_1c : groupOK es1c Binary73.E5T3.fs7_9 = true := by decide +kernel
theorem scan7_9_1d : groupOK es1d Binary73.E5T3.fs7_9 = true := by decide +kernel
theorem scan7_9_2a : groupOK es2a Binary73.E5T3.fs7_9 = true := by decide +kernel
theorem scan7_9_2b : groupOK es2b Binary73.E5T3.fs7_9 = true := by decide +kernel
theorem scan7_9_2c : groupOK es2c Binary73.E5T3.fs7_9 = true := by decide +kernel
theorem scan7_9_2d : groupOK es2d Binary73.E5T3.fs7_9 = true := by decide +kernel

theorem group7_9 : groupOK blocks.flatten Binary73.E5T3.fs7_9 = true :=
  join_blocks Binary73.E5T3.fs7_9 scan7_9_1a scan7_9_1b scan7_9_1c scan7_9_1d scan7_9_2a scan7_9_2b scan7_9_2c scan7_9_2d

theorem scan7_10_1a : groupOK es1a Binary73.E5T3.fs7_10 = true := by decide +kernel
theorem scan7_10_1b : groupOK es1b Binary73.E5T3.fs7_10 = true := by decide +kernel
theorem scan7_10_1c : groupOK es1c Binary73.E5T3.fs7_10 = true := by decide +kernel
theorem scan7_10_1d : groupOK es1d Binary73.E5T3.fs7_10 = true := by decide +kernel
theorem scan7_10_2a : groupOK es2a Binary73.E5T3.fs7_10 = true := by decide +kernel
theorem scan7_10_2b : groupOK es2b Binary73.E5T3.fs7_10 = true := by decide +kernel
theorem scan7_10_2c : groupOK es2c Binary73.E5T3.fs7_10 = true := by decide +kernel
theorem scan7_10_2d : groupOK es2d Binary73.E5T3.fs7_10 = true := by decide +kernel

theorem group7_10 : groupOK blocks.flatten Binary73.E5T3.fs7_10 = true :=
  join_blocks Binary73.E5T3.fs7_10 scan7_10_1a scan7_10_1b scan7_10_1c scan7_10_1d scan7_10_2a scan7_10_2b scan7_10_2c scan7_10_2d

theorem scan7_11_1a : groupOK es1a Binary73.E5T3.fs7_11 = true := by decide +kernel
theorem scan7_11_1b : groupOK es1b Binary73.E5T3.fs7_11 = true := by decide +kernel
theorem scan7_11_1c : groupOK es1c Binary73.E5T3.fs7_11 = true := by decide +kernel
theorem scan7_11_1d : groupOK es1d Binary73.E5T3.fs7_11 = true := by decide +kernel
theorem scan7_11_2a : groupOK es2a Binary73.E5T3.fs7_11 = true := by decide +kernel
theorem scan7_11_2b : groupOK es2b Binary73.E5T3.fs7_11 = true := by decide +kernel
theorem scan7_11_2c : groupOK es2c Binary73.E5T3.fs7_11 = true := by decide +kernel
theorem scan7_11_2d : groupOK es2d Binary73.E5T3.fs7_11 = true := by decide +kernel

theorem group7_11 : groupOK blocks.flatten Binary73.E5T3.fs7_11 = true :=
  join_blocks Binary73.E5T3.fs7_11 scan7_11_1a scan7_11_1b scan7_11_1c scan7_11_1d scan7_11_2a scan7_11_2b scan7_11_2c scan7_11_2d

theorem scan7_12_1a : groupOK es1a Binary73.E5T3.fs7_12 = true := by decide +kernel
theorem scan7_12_1b : groupOK es1b Binary73.E5T3.fs7_12 = true := by decide +kernel
theorem scan7_12_1c : groupOK es1c Binary73.E5T3.fs7_12 = true := by decide +kernel
theorem scan7_12_1d : groupOK es1d Binary73.E5T3.fs7_12 = true := by decide +kernel
theorem scan7_12_2a : groupOK es2a Binary73.E5T3.fs7_12 = true := by decide +kernel
theorem scan7_12_2b : groupOK es2b Binary73.E5T3.fs7_12 = true := by decide +kernel
theorem scan7_12_2c : groupOK es2c Binary73.E5T3.fs7_12 = true := by decide +kernel
theorem scan7_12_2d : groupOK es2d Binary73.E5T3.fs7_12 = true := by decide +kernel

theorem group7_12 : groupOK blocks.flatten Binary73.E5T3.fs7_12 = true :=
  join_blocks Binary73.E5T3.fs7_12 scan7_12_1a scan7_12_1b scan7_12_1c scan7_12_1d scan7_12_2a scan7_12_2b scan7_12_2c scan7_12_2d

#check Binary73.E6T2.scan7_7_1a
#check Binary73.E6T2.scan7_7_1b
#check Binary73.E6T2.scan7_7_1c
#check Binary73.E6T2.scan7_7_1d
#check Binary73.E6T2.scan7_7_2a
#check Binary73.E6T2.scan7_7_2b
#check Binary73.E6T2.scan7_7_2c
#check Binary73.E6T2.scan7_7_2d
#check Binary73.E6T2.group7_7
#check Binary73.E6T2.scan7_8_1a
#check Binary73.E6T2.scan7_8_1b
#check Binary73.E6T2.scan7_8_1c
#check Binary73.E6T2.scan7_8_1d
#check Binary73.E6T2.scan7_8_2a
#check Binary73.E6T2.scan7_8_2b
#check Binary73.E6T2.scan7_8_2c
#check Binary73.E6T2.scan7_8_2d
#check Binary73.E6T2.group7_8
#check Binary73.E6T2.scan7_9_1a
#check Binary73.E6T2.scan7_9_1b
#check Binary73.E6T2.scan7_9_1c
#check Binary73.E6T2.scan7_9_1d
#check Binary73.E6T2.scan7_9_2a
#check Binary73.E6T2.scan7_9_2b
#check Binary73.E6T2.scan7_9_2c
#check Binary73.E6T2.scan7_9_2d
#check Binary73.E6T2.group7_9
#check Binary73.E6T2.scan7_10_1a
#check Binary73.E6T2.scan7_10_1b
#check Binary73.E6T2.scan7_10_1c
#check Binary73.E6T2.scan7_10_1d
#check Binary73.E6T2.scan7_10_2a
#check Binary73.E6T2.scan7_10_2b
#check Binary73.E6T2.scan7_10_2c
#check Binary73.E6T2.scan7_10_2d
#check Binary73.E6T2.group7_10
#check Binary73.E6T2.scan7_11_1a
#check Binary73.E6T2.scan7_11_1b
#check Binary73.E6T2.scan7_11_1c
#check Binary73.E6T2.scan7_11_1d
#check Binary73.E6T2.scan7_11_2a
#check Binary73.E6T2.scan7_11_2b
#check Binary73.E6T2.scan7_11_2c
#check Binary73.E6T2.scan7_11_2d
#check Binary73.E6T2.group7_11
#check Binary73.E6T2.scan7_12_1a
#check Binary73.E6T2.scan7_12_1b
#check Binary73.E6T2.scan7_12_1c
#check Binary73.E6T2.scan7_12_1d
#check Binary73.E6T2.scan7_12_2a
#check Binary73.E6T2.scan7_12_2b
#check Binary73.E6T2.scan7_12_2c
#check Binary73.E6T2.scan7_12_2d
#check Binary73.E6T2.group7_12

#print axioms Binary73.E6T2.scan7_7_1a
#print axioms Binary73.E6T2.scan7_7_1b
#print axioms Binary73.E6T2.scan7_7_1c
#print axioms Binary73.E6T2.scan7_7_1d
#print axioms Binary73.E6T2.scan7_7_2a
#print axioms Binary73.E6T2.scan7_7_2b
#print axioms Binary73.E6T2.scan7_7_2c
#print axioms Binary73.E6T2.scan7_7_2d
#print axioms Binary73.E6T2.group7_7
#print axioms Binary73.E6T2.scan7_8_1a
#print axioms Binary73.E6T2.scan7_8_1b
#print axioms Binary73.E6T2.scan7_8_1c
#print axioms Binary73.E6T2.scan7_8_1d
#print axioms Binary73.E6T2.scan7_8_2a
#print axioms Binary73.E6T2.scan7_8_2b
#print axioms Binary73.E6T2.scan7_8_2c
#print axioms Binary73.E6T2.scan7_8_2d
#print axioms Binary73.E6T2.group7_8
#print axioms Binary73.E6T2.scan7_9_1a
#print axioms Binary73.E6T2.scan7_9_1b
#print axioms Binary73.E6T2.scan7_9_1c
#print axioms Binary73.E6T2.scan7_9_1d
#print axioms Binary73.E6T2.scan7_9_2a
#print axioms Binary73.E6T2.scan7_9_2b
#print axioms Binary73.E6T2.scan7_9_2c
#print axioms Binary73.E6T2.scan7_9_2d
#print axioms Binary73.E6T2.group7_9
#print axioms Binary73.E6T2.scan7_10_1a
#print axioms Binary73.E6T2.scan7_10_1b
#print axioms Binary73.E6T2.scan7_10_1c
#print axioms Binary73.E6T2.scan7_10_1d
#print axioms Binary73.E6T2.scan7_10_2a
#print axioms Binary73.E6T2.scan7_10_2b
#print axioms Binary73.E6T2.scan7_10_2c
#print axioms Binary73.E6T2.scan7_10_2d
#print axioms Binary73.E6T2.group7_10
#print axioms Binary73.E6T2.scan7_11_1a
#print axioms Binary73.E6T2.scan7_11_1b
#print axioms Binary73.E6T2.scan7_11_1c
#print axioms Binary73.E6T2.scan7_11_1d
#print axioms Binary73.E6T2.scan7_11_2a
#print axioms Binary73.E6T2.scan7_11_2b
#print axioms Binary73.E6T2.scan7_11_2c
#print axioms Binary73.E6T2.scan7_11_2d
#print axioms Binary73.E6T2.group7_11
#print axioms Binary73.E6T2.scan7_12_1a
#print axioms Binary73.E6T2.scan7_12_1b
#print axioms Binary73.E6T2.scan7_12_1c
#print axioms Binary73.E6T2.scan7_12_1d
#print axioms Binary73.E6T2.scan7_12_2a
#print axioms Binary73.E6T2.scan7_12_2b
#print axioms Binary73.E6T2.scan7_12_2c
#print axioms Binary73.E6T2.scan7_12_2d
#print axioms Binary73.E6T2.group7_12

end Binary73.E6T2
