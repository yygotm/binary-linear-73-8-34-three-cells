import Binary73.E6Check119
import Binary73.E6ETable119
import Binary73.E5Bands118
import Binary73.F1Tables113
import Binary73.E5TableA118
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

theorem scan0_6_1a : groupOK es1a Binary73.E5T3.fs0_6 = true := by decide +kernel
theorem scan0_6_1b : groupOK es1b Binary73.E5T3.fs0_6 = true := by decide +kernel
theorem scan0_6_1c : groupOK es1c Binary73.E5T3.fs0_6 = true := by decide +kernel
theorem scan0_6_1d : groupOK es1d Binary73.E5T3.fs0_6 = true := by decide +kernel
theorem scan0_6_2a : groupOK es2a Binary73.E5T3.fs0_6 = true := by decide +kernel
theorem scan0_6_2b : groupOK es2b Binary73.E5T3.fs0_6 = true := by decide +kernel
theorem scan0_6_2c : groupOK es2c Binary73.E5T3.fs0_6 = true := by decide +kernel
theorem scan0_6_2d : groupOK es2d Binary73.E5T3.fs0_6 = true := by decide +kernel

theorem group0_6 : groupOK blocks.flatten Binary73.E5T3.fs0_6 = true :=
  join_blocks Binary73.E5T3.fs0_6 scan0_6_1a scan0_6_1b scan0_6_1c scan0_6_1d scan0_6_2a scan0_6_2b scan0_6_2c scan0_6_2d

theorem scan0_7_1a : groupOK es1a Binary73.E5T3.fs0_7 = true := by decide +kernel
theorem scan0_7_1b : groupOK es1b Binary73.E5T3.fs0_7 = true := by decide +kernel
theorem scan0_7_1c : groupOK es1c Binary73.E5T3.fs0_7 = true := by decide +kernel
theorem scan0_7_1d : groupOK es1d Binary73.E5T3.fs0_7 = true := by decide +kernel
theorem scan0_7_2a : groupOK es2a Binary73.E5T3.fs0_7 = true := by decide +kernel
theorem scan0_7_2b : groupOK es2b Binary73.E5T3.fs0_7 = true := by decide +kernel
theorem scan0_7_2c : groupOK es2c Binary73.E5T3.fs0_7 = true := by decide +kernel
theorem scan0_7_2d : groupOK es2d Binary73.E5T3.fs0_7 = true := by decide +kernel

theorem group0_7 : groupOK blocks.flatten Binary73.E5T3.fs0_7 = true :=
  join_blocks Binary73.E5T3.fs0_7 scan0_7_1a scan0_7_1b scan0_7_1c scan0_7_1d scan0_7_2a scan0_7_2b scan0_7_2c scan0_7_2d

theorem scan0_8_1a : groupOK es1a Binary73.E5T3.fs0_8 = true := by decide +kernel
theorem scan0_8_1b : groupOK es1b Binary73.E5T3.fs0_8 = true := by decide +kernel
theorem scan0_8_1c : groupOK es1c Binary73.E5T3.fs0_8 = true := by decide +kernel
theorem scan0_8_1d : groupOK es1d Binary73.E5T3.fs0_8 = true := by decide +kernel
theorem scan0_8_2a : groupOK es2a Binary73.E5T3.fs0_8 = true := by decide +kernel
theorem scan0_8_2b : groupOK es2b Binary73.E5T3.fs0_8 = true := by decide +kernel
theorem scan0_8_2c : groupOK es2c Binary73.E5T3.fs0_8 = true := by decide +kernel
theorem scan0_8_2d : groupOK es2d Binary73.E5T3.fs0_8 = true := by decide +kernel

theorem group0_8 : groupOK blocks.flatten Binary73.E5T3.fs0_8 = true :=
  join_blocks Binary73.E5T3.fs0_8 scan0_8_1a scan0_8_1b scan0_8_1c scan0_8_1d scan0_8_2a scan0_8_2b scan0_8_2c scan0_8_2d

theorem scan0_9_1a : groupOK es1a Binary73.E5T3.fs0_9 = true := by decide +kernel
theorem scan0_9_1b : groupOK es1b Binary73.E5T3.fs0_9 = true := by decide +kernel
theorem scan0_9_1c : groupOK es1c Binary73.E5T3.fs0_9 = true := by decide +kernel
theorem scan0_9_1d : groupOK es1d Binary73.E5T3.fs0_9 = true := by decide +kernel
theorem scan0_9_2a : groupOK es2a Binary73.E5T3.fs0_9 = true := by decide +kernel
theorem scan0_9_2b : groupOK es2b Binary73.E5T3.fs0_9 = true := by decide +kernel
theorem scan0_9_2c : groupOK es2c Binary73.E5T3.fs0_9 = true := by decide +kernel
theorem scan0_9_2d : groupOK es2d Binary73.E5T3.fs0_9 = true := by decide +kernel

theorem group0_9 : groupOK blocks.flatten Binary73.E5T3.fs0_9 = true :=
  join_blocks Binary73.E5T3.fs0_9 scan0_9_1a scan0_9_1b scan0_9_1c scan0_9_1d scan0_9_2a scan0_9_2b scan0_9_2c scan0_9_2d

theorem scan0_10_1a : groupOK es1a Binary73.E5T3.fs0_10 = true := by decide +kernel
theorem scan0_10_1b : groupOK es1b Binary73.E5T3.fs0_10 = true := by decide +kernel
theorem scan0_10_1c : groupOK es1c Binary73.E5T3.fs0_10 = true := by decide +kernel
theorem scan0_10_1d : groupOK es1d Binary73.E5T3.fs0_10 = true := by decide +kernel
theorem scan0_10_2a : groupOK es2a Binary73.E5T3.fs0_10 = true := by decide +kernel
theorem scan0_10_2b : groupOK es2b Binary73.E5T3.fs0_10 = true := by decide +kernel
theorem scan0_10_2c : groupOK es2c Binary73.E5T3.fs0_10 = true := by decide +kernel
theorem scan0_10_2d : groupOK es2d Binary73.E5T3.fs0_10 = true := by decide +kernel

theorem group0_10 : groupOK blocks.flatten Binary73.E5T3.fs0_10 = true :=
  join_blocks Binary73.E5T3.fs0_10 scan0_10_1a scan0_10_1b scan0_10_1c scan0_10_1d scan0_10_2a scan0_10_2b scan0_10_2c scan0_10_2d

#check Binary73.E6T2.scan0_6_1a
#check Binary73.E6T2.scan0_6_1b
#check Binary73.E6T2.scan0_6_1c
#check Binary73.E6T2.scan0_6_1d
#check Binary73.E6T2.scan0_6_2a
#check Binary73.E6T2.scan0_6_2b
#check Binary73.E6T2.scan0_6_2c
#check Binary73.E6T2.scan0_6_2d
#check Binary73.E6T2.group0_6
#check Binary73.E6T2.scan0_7_1a
#check Binary73.E6T2.scan0_7_1b
#check Binary73.E6T2.scan0_7_1c
#check Binary73.E6T2.scan0_7_1d
#check Binary73.E6T2.scan0_7_2a
#check Binary73.E6T2.scan0_7_2b
#check Binary73.E6T2.scan0_7_2c
#check Binary73.E6T2.scan0_7_2d
#check Binary73.E6T2.group0_7
#check Binary73.E6T2.scan0_8_1a
#check Binary73.E6T2.scan0_8_1b
#check Binary73.E6T2.scan0_8_1c
#check Binary73.E6T2.scan0_8_1d
#check Binary73.E6T2.scan0_8_2a
#check Binary73.E6T2.scan0_8_2b
#check Binary73.E6T2.scan0_8_2c
#check Binary73.E6T2.scan0_8_2d
#check Binary73.E6T2.group0_8
#check Binary73.E6T2.scan0_9_1a
#check Binary73.E6T2.scan0_9_1b
#check Binary73.E6T2.scan0_9_1c
#check Binary73.E6T2.scan0_9_1d
#check Binary73.E6T2.scan0_9_2a
#check Binary73.E6T2.scan0_9_2b
#check Binary73.E6T2.scan0_9_2c
#check Binary73.E6T2.scan0_9_2d
#check Binary73.E6T2.group0_9
#check Binary73.E6T2.scan0_10_1a
#check Binary73.E6T2.scan0_10_1b
#check Binary73.E6T2.scan0_10_1c
#check Binary73.E6T2.scan0_10_1d
#check Binary73.E6T2.scan0_10_2a
#check Binary73.E6T2.scan0_10_2b
#check Binary73.E6T2.scan0_10_2c
#check Binary73.E6T2.scan0_10_2d
#check Binary73.E6T2.group0_10

#print axioms Binary73.E6T2.scan0_6_1a
#print axioms Binary73.E6T2.scan0_6_1b
#print axioms Binary73.E6T2.scan0_6_1c
#print axioms Binary73.E6T2.scan0_6_1d
#print axioms Binary73.E6T2.scan0_6_2a
#print axioms Binary73.E6T2.scan0_6_2b
#print axioms Binary73.E6T2.scan0_6_2c
#print axioms Binary73.E6T2.scan0_6_2d
#print axioms Binary73.E6T2.group0_6
#print axioms Binary73.E6T2.scan0_7_1a
#print axioms Binary73.E6T2.scan0_7_1b
#print axioms Binary73.E6T2.scan0_7_1c
#print axioms Binary73.E6T2.scan0_7_1d
#print axioms Binary73.E6T2.scan0_7_2a
#print axioms Binary73.E6T2.scan0_7_2b
#print axioms Binary73.E6T2.scan0_7_2c
#print axioms Binary73.E6T2.scan0_7_2d
#print axioms Binary73.E6T2.group0_7
#print axioms Binary73.E6T2.scan0_8_1a
#print axioms Binary73.E6T2.scan0_8_1b
#print axioms Binary73.E6T2.scan0_8_1c
#print axioms Binary73.E6T2.scan0_8_1d
#print axioms Binary73.E6T2.scan0_8_2a
#print axioms Binary73.E6T2.scan0_8_2b
#print axioms Binary73.E6T2.scan0_8_2c
#print axioms Binary73.E6T2.scan0_8_2d
#print axioms Binary73.E6T2.group0_8
#print axioms Binary73.E6T2.scan0_9_1a
#print axioms Binary73.E6T2.scan0_9_1b
#print axioms Binary73.E6T2.scan0_9_1c
#print axioms Binary73.E6T2.scan0_9_1d
#print axioms Binary73.E6T2.scan0_9_2a
#print axioms Binary73.E6T2.scan0_9_2b
#print axioms Binary73.E6T2.scan0_9_2c
#print axioms Binary73.E6T2.scan0_9_2d
#print axioms Binary73.E6T2.group0_9
#print axioms Binary73.E6T2.scan0_10_1a
#print axioms Binary73.E6T2.scan0_10_1b
#print axioms Binary73.E6T2.scan0_10_1c
#print axioms Binary73.E6T2.scan0_10_1d
#print axioms Binary73.E6T2.scan0_10_2a
#print axioms Binary73.E6T2.scan0_10_2b
#print axioms Binary73.E6T2.scan0_10_2c
#print axioms Binary73.E6T2.scan0_10_2d
#print axioms Binary73.E6T2.group0_10

end Binary73.E6T2
