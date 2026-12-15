import Binary73.E6Check119
import Binary73.E6ETable119
import Binary73.E5Bands118
import Binary73.F1Tables113
import Binary73.E5TableD118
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

theorem scan3_5_1a : groupOK es1a Binary73.E5T3.fs3_5 = true := by decide +kernel
theorem scan3_5_1b : groupOK es1b Binary73.E5T3.fs3_5 = true := by decide +kernel
theorem scan3_5_1c : groupOK es1c Binary73.E5T3.fs3_5 = true := by decide +kernel
theorem scan3_5_1d : groupOK es1d Binary73.E5T3.fs3_5 = true := by decide +kernel
theorem scan3_5_2a : groupOK es2a Binary73.E5T3.fs3_5 = true := by decide +kernel
theorem scan3_5_2b : groupOK es2b Binary73.E5T3.fs3_5 = true := by decide +kernel
theorem scan3_5_2c : groupOK es2c Binary73.E5T3.fs3_5 = true := by decide +kernel
theorem scan3_5_2d : groupOK es2d Binary73.E5T3.fs3_5 = true := by decide +kernel

theorem group3_5 : groupOK blocks.flatten Binary73.E5T3.fs3_5 = true :=
  join_blocks Binary73.E5T3.fs3_5 scan3_5_1a scan3_5_1b scan3_5_1c scan3_5_1d scan3_5_2a scan3_5_2b scan3_5_2c scan3_5_2d

theorem scan3_6_1a : groupOK es1a Binary73.E5T3.fs3_6 = true := by decide +kernel
theorem scan3_6_1b : groupOK es1b Binary73.E5T3.fs3_6 = true := by decide +kernel
theorem scan3_6_1c : groupOK es1c Binary73.E5T3.fs3_6 = true := by decide +kernel
theorem scan3_6_1d : groupOK es1d Binary73.E5T3.fs3_6 = true := by decide +kernel
theorem scan3_6_2a : groupOK es2a Binary73.E5T3.fs3_6 = true := by decide +kernel
theorem scan3_6_2b : groupOK es2b Binary73.E5T3.fs3_6 = true := by decide +kernel
theorem scan3_6_2c : groupOK es2c Binary73.E5T3.fs3_6 = true := by decide +kernel
theorem scan3_6_2d : groupOK es2d Binary73.E5T3.fs3_6 = true := by decide +kernel

theorem group3_6 : groupOK blocks.flatten Binary73.E5T3.fs3_6 = true :=
  join_blocks Binary73.E5T3.fs3_6 scan3_6_1a scan3_6_1b scan3_6_1c scan3_6_1d scan3_6_2a scan3_6_2b scan3_6_2c scan3_6_2d

theorem scan3_7_1a : groupOK es1a Binary73.E5T3.fs3_7 = true := by decide +kernel
theorem scan3_7_1b : groupOK es1b Binary73.E5T3.fs3_7 = true := by decide +kernel
theorem scan3_7_1c : groupOK es1c Binary73.E5T3.fs3_7 = true := by decide +kernel
theorem scan3_7_1d : groupOK es1d Binary73.E5T3.fs3_7 = true := by decide +kernel
theorem scan3_7_2a : groupOK es2a Binary73.E5T3.fs3_7 = true := by decide +kernel
theorem scan3_7_2b : groupOK es2b Binary73.E5T3.fs3_7 = true := by decide +kernel
theorem scan3_7_2c : groupOK es2c Binary73.E5T3.fs3_7 = true := by decide +kernel
theorem scan3_7_2d : groupOK es2d Binary73.E5T3.fs3_7 = true := by decide +kernel

theorem group3_7 : groupOK blocks.flatten Binary73.E5T3.fs3_7 = true :=
  join_blocks Binary73.E5T3.fs3_7 scan3_7_1a scan3_7_1b scan3_7_1c scan3_7_1d scan3_7_2a scan3_7_2b scan3_7_2c scan3_7_2d

theorem scan3_8_1a : groupOK es1a Binary73.E5T3.fs3_8 = true := by decide +kernel
theorem scan3_8_1b : groupOK es1b Binary73.E5T3.fs3_8 = true := by decide +kernel
theorem scan3_8_1c : groupOK es1c Binary73.E5T3.fs3_8 = true := by decide +kernel
theorem scan3_8_1d : groupOK es1d Binary73.E5T3.fs3_8 = true := by decide +kernel
theorem scan3_8_2a : groupOK es2a Binary73.E5T3.fs3_8 = true := by decide +kernel
theorem scan3_8_2b : groupOK es2b Binary73.E5T3.fs3_8 = true := by decide +kernel
theorem scan3_8_2c : groupOK es2c Binary73.E5T3.fs3_8 = true := by decide +kernel
theorem scan3_8_2d : groupOK es2d Binary73.E5T3.fs3_8 = true := by decide +kernel

theorem group3_8 : groupOK blocks.flatten Binary73.E5T3.fs3_8 = true :=
  join_blocks Binary73.E5T3.fs3_8 scan3_8_1a scan3_8_1b scan3_8_1c scan3_8_1d scan3_8_2a scan3_8_2b scan3_8_2c scan3_8_2d

#check Binary73.E6T2.scan3_5_1a
#check Binary73.E6T2.scan3_5_1b
#check Binary73.E6T2.scan3_5_1c
#check Binary73.E6T2.scan3_5_1d
#check Binary73.E6T2.scan3_5_2a
#check Binary73.E6T2.scan3_5_2b
#check Binary73.E6T2.scan3_5_2c
#check Binary73.E6T2.scan3_5_2d
#check Binary73.E6T2.group3_5
#check Binary73.E6T2.scan3_6_1a
#check Binary73.E6T2.scan3_6_1b
#check Binary73.E6T2.scan3_6_1c
#check Binary73.E6T2.scan3_6_1d
#check Binary73.E6T2.scan3_6_2a
#check Binary73.E6T2.scan3_6_2b
#check Binary73.E6T2.scan3_6_2c
#check Binary73.E6T2.scan3_6_2d
#check Binary73.E6T2.group3_6
#check Binary73.E6T2.scan3_7_1a
#check Binary73.E6T2.scan3_7_1b
#check Binary73.E6T2.scan3_7_1c
#check Binary73.E6T2.scan3_7_1d
#check Binary73.E6T2.scan3_7_2a
#check Binary73.E6T2.scan3_7_2b
#check Binary73.E6T2.scan3_7_2c
#check Binary73.E6T2.scan3_7_2d
#check Binary73.E6T2.group3_7
#check Binary73.E6T2.scan3_8_1a
#check Binary73.E6T2.scan3_8_1b
#check Binary73.E6T2.scan3_8_1c
#check Binary73.E6T2.scan3_8_1d
#check Binary73.E6T2.scan3_8_2a
#check Binary73.E6T2.scan3_8_2b
#check Binary73.E6T2.scan3_8_2c
#check Binary73.E6T2.scan3_8_2d
#check Binary73.E6T2.group3_8

#print axioms Binary73.E6T2.scan3_5_1a
#print axioms Binary73.E6T2.scan3_5_1b
#print axioms Binary73.E6T2.scan3_5_1c
#print axioms Binary73.E6T2.scan3_5_1d
#print axioms Binary73.E6T2.scan3_5_2a
#print axioms Binary73.E6T2.scan3_5_2b
#print axioms Binary73.E6T2.scan3_5_2c
#print axioms Binary73.E6T2.scan3_5_2d
#print axioms Binary73.E6T2.group3_5
#print axioms Binary73.E6T2.scan3_6_1a
#print axioms Binary73.E6T2.scan3_6_1b
#print axioms Binary73.E6T2.scan3_6_1c
#print axioms Binary73.E6T2.scan3_6_1d
#print axioms Binary73.E6T2.scan3_6_2a
#print axioms Binary73.E6T2.scan3_6_2b
#print axioms Binary73.E6T2.scan3_6_2c
#print axioms Binary73.E6T2.scan3_6_2d
#print axioms Binary73.E6T2.group3_6
#print axioms Binary73.E6T2.scan3_7_1a
#print axioms Binary73.E6T2.scan3_7_1b
#print axioms Binary73.E6T2.scan3_7_1c
#print axioms Binary73.E6T2.scan3_7_1d
#print axioms Binary73.E6T2.scan3_7_2a
#print axioms Binary73.E6T2.scan3_7_2b
#print axioms Binary73.E6T2.scan3_7_2c
#print axioms Binary73.E6T2.scan3_7_2d
#print axioms Binary73.E6T2.group3_7
#print axioms Binary73.E6T2.scan3_8_1a
#print axioms Binary73.E6T2.scan3_8_1b
#print axioms Binary73.E6T2.scan3_8_1c
#print axioms Binary73.E6T2.scan3_8_1d
#print axioms Binary73.E6T2.scan3_8_2a
#print axioms Binary73.E6T2.scan3_8_2b
#print axioms Binary73.E6T2.scan3_8_2c
#print axioms Binary73.E6T2.scan3_8_2d
#print axioms Binary73.E6T2.group3_8

end Binary73.E6T2
