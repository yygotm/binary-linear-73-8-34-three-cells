import Binary73.E6Check119
import Binary73.E6ETable119
import Binary73.E5Bands118
import Binary73.F1Tables113
import Binary73.E5TableC118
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

theorem scan2_0_1a : groupOK es1a Binary73.E5T3.fs2_0 = true := by decide +kernel
theorem scan2_0_1b : groupOK es1b Binary73.E5T3.fs2_0 = true := by decide +kernel
theorem scan2_0_1c : groupOK es1c Binary73.E5T3.fs2_0 = true := by decide +kernel
theorem scan2_0_1d : groupOK es1d Binary73.E5T3.fs2_0 = true := by decide +kernel
theorem scan2_0_2a : groupOK es2a Binary73.E5T3.fs2_0 = true := by decide +kernel
theorem scan2_0_2b : groupOK es2b Binary73.E5T3.fs2_0 = true := by decide +kernel
theorem scan2_0_2c : groupOK es2c Binary73.E5T3.fs2_0 = true := by decide +kernel
theorem scan2_0_2d : groupOK es2d Binary73.E5T3.fs2_0 = true := by decide +kernel

theorem group2_0 : groupOK blocks.flatten Binary73.E5T3.fs2_0 = true :=
  join_blocks Binary73.E5T3.fs2_0 scan2_0_1a scan2_0_1b scan2_0_1c scan2_0_1d scan2_0_2a scan2_0_2b scan2_0_2c scan2_0_2d

theorem scan2_1_1a : groupOK es1a Binary73.E5T3.fs2_1 = true := by decide +kernel
theorem scan2_1_1b : groupOK es1b Binary73.E5T3.fs2_1 = true := by decide +kernel
theorem scan2_1_1c : groupOK es1c Binary73.E5T3.fs2_1 = true := by decide +kernel
theorem scan2_1_1d : groupOK es1d Binary73.E5T3.fs2_1 = true := by decide +kernel
theorem scan2_1_2a : groupOK es2a Binary73.E5T3.fs2_1 = true := by decide +kernel
theorem scan2_1_2b : groupOK es2b Binary73.E5T3.fs2_1 = true := by decide +kernel
theorem scan2_1_2c : groupOK es2c Binary73.E5T3.fs2_1 = true := by decide +kernel
theorem scan2_1_2d : groupOK es2d Binary73.E5T3.fs2_1 = true := by decide +kernel

theorem group2_1 : groupOK blocks.flatten Binary73.E5T3.fs2_1 = true :=
  join_blocks Binary73.E5T3.fs2_1 scan2_1_1a scan2_1_1b scan2_1_1c scan2_1_1d scan2_1_2a scan2_1_2b scan2_1_2c scan2_1_2d

theorem scan2_2_1a : groupOK es1a Binary73.E5T3.fs2_2 = true := by decide +kernel
theorem scan2_2_1b : groupOK es1b Binary73.E5T3.fs2_2 = true := by decide +kernel
theorem scan2_2_1c : groupOK es1c Binary73.E5T3.fs2_2 = true := by decide +kernel
theorem scan2_2_1d : groupOK es1d Binary73.E5T3.fs2_2 = true := by decide +kernel
theorem scan2_2_2a : groupOK es2a Binary73.E5T3.fs2_2 = true := by decide +kernel
theorem scan2_2_2b : groupOK es2b Binary73.E5T3.fs2_2 = true := by decide +kernel
theorem scan2_2_2c : groupOK es2c Binary73.E5T3.fs2_2 = true := by decide +kernel
theorem scan2_2_2d : groupOK es2d Binary73.E5T3.fs2_2 = true := by decide +kernel

theorem group2_2 : groupOK blocks.flatten Binary73.E5T3.fs2_2 = true :=
  join_blocks Binary73.E5T3.fs2_2 scan2_2_1a scan2_2_1b scan2_2_1c scan2_2_1d scan2_2_2a scan2_2_2b scan2_2_2c scan2_2_2d

theorem scan2_3_1a : groupOK es1a Binary73.E5T3.fs2_3 = true := by decide +kernel
theorem scan2_3_1b : groupOK es1b Binary73.E5T3.fs2_3 = true := by decide +kernel
theorem scan2_3_1c : groupOK es1c Binary73.E5T3.fs2_3 = true := by decide +kernel
theorem scan2_3_1d : groupOK es1d Binary73.E5T3.fs2_3 = true := by decide +kernel
theorem scan2_3_2a : groupOK es2a Binary73.E5T3.fs2_3 = true := by decide +kernel
theorem scan2_3_2b : groupOK es2b Binary73.E5T3.fs2_3 = true := by decide +kernel
theorem scan2_3_2c : groupOK es2c Binary73.E5T3.fs2_3 = true := by decide +kernel
theorem scan2_3_2d : groupOK es2d Binary73.E5T3.fs2_3 = true := by decide +kernel

theorem group2_3 : groupOK blocks.flatten Binary73.E5T3.fs2_3 = true :=
  join_blocks Binary73.E5T3.fs2_3 scan2_3_1a scan2_3_1b scan2_3_1c scan2_3_1d scan2_3_2a scan2_3_2b scan2_3_2c scan2_3_2d

#check Binary73.E6T2.scan2_0_1a
#check Binary73.E6T2.scan2_0_1b
#check Binary73.E6T2.scan2_0_1c
#check Binary73.E6T2.scan2_0_1d
#check Binary73.E6T2.scan2_0_2a
#check Binary73.E6T2.scan2_0_2b
#check Binary73.E6T2.scan2_0_2c
#check Binary73.E6T2.scan2_0_2d
#check Binary73.E6T2.group2_0
#check Binary73.E6T2.scan2_1_1a
#check Binary73.E6T2.scan2_1_1b
#check Binary73.E6T2.scan2_1_1c
#check Binary73.E6T2.scan2_1_1d
#check Binary73.E6T2.scan2_1_2a
#check Binary73.E6T2.scan2_1_2b
#check Binary73.E6T2.scan2_1_2c
#check Binary73.E6T2.scan2_1_2d
#check Binary73.E6T2.group2_1
#check Binary73.E6T2.scan2_2_1a
#check Binary73.E6T2.scan2_2_1b
#check Binary73.E6T2.scan2_2_1c
#check Binary73.E6T2.scan2_2_1d
#check Binary73.E6T2.scan2_2_2a
#check Binary73.E6T2.scan2_2_2b
#check Binary73.E6T2.scan2_2_2c
#check Binary73.E6T2.scan2_2_2d
#check Binary73.E6T2.group2_2
#check Binary73.E6T2.scan2_3_1a
#check Binary73.E6T2.scan2_3_1b
#check Binary73.E6T2.scan2_3_1c
#check Binary73.E6T2.scan2_3_1d
#check Binary73.E6T2.scan2_3_2a
#check Binary73.E6T2.scan2_3_2b
#check Binary73.E6T2.scan2_3_2c
#check Binary73.E6T2.scan2_3_2d
#check Binary73.E6T2.group2_3

#print axioms Binary73.E6T2.scan2_0_1a
#print axioms Binary73.E6T2.scan2_0_1b
#print axioms Binary73.E6T2.scan2_0_1c
#print axioms Binary73.E6T2.scan2_0_1d
#print axioms Binary73.E6T2.scan2_0_2a
#print axioms Binary73.E6T2.scan2_0_2b
#print axioms Binary73.E6T2.scan2_0_2c
#print axioms Binary73.E6T2.scan2_0_2d
#print axioms Binary73.E6T2.group2_0
#print axioms Binary73.E6T2.scan2_1_1a
#print axioms Binary73.E6T2.scan2_1_1b
#print axioms Binary73.E6T2.scan2_1_1c
#print axioms Binary73.E6T2.scan2_1_1d
#print axioms Binary73.E6T2.scan2_1_2a
#print axioms Binary73.E6T2.scan2_1_2b
#print axioms Binary73.E6T2.scan2_1_2c
#print axioms Binary73.E6T2.scan2_1_2d
#print axioms Binary73.E6T2.group2_1
#print axioms Binary73.E6T2.scan2_2_1a
#print axioms Binary73.E6T2.scan2_2_1b
#print axioms Binary73.E6T2.scan2_2_1c
#print axioms Binary73.E6T2.scan2_2_1d
#print axioms Binary73.E6T2.scan2_2_2a
#print axioms Binary73.E6T2.scan2_2_2b
#print axioms Binary73.E6T2.scan2_2_2c
#print axioms Binary73.E6T2.scan2_2_2d
#print axioms Binary73.E6T2.group2_2
#print axioms Binary73.E6T2.scan2_3_1a
#print axioms Binary73.E6T2.scan2_3_1b
#print axioms Binary73.E6T2.scan2_3_1c
#print axioms Binary73.E6T2.scan2_3_1d
#print axioms Binary73.E6T2.scan2_3_2a
#print axioms Binary73.E6T2.scan2_3_2b
#print axioms Binary73.E6T2.scan2_3_2c
#print axioms Binary73.E6T2.scan2_3_2d
#print axioms Binary73.E6T2.group2_3

end Binary73.E6T2
