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

theorem scan2_4_1a : groupOK es1a Binary73.E5T3.fs2_4 = true := by decide +kernel
theorem scan2_4_1b : groupOK es1b Binary73.E5T3.fs2_4 = true := by decide +kernel
theorem scan2_4_1c : groupOK es1c Binary73.E5T3.fs2_4 = true := by decide +kernel
theorem scan2_4_1d : groupOK es1d Binary73.E5T3.fs2_4 = true := by decide +kernel
theorem scan2_4_2a : groupOK es2a Binary73.E5T3.fs2_4 = true := by decide +kernel
theorem scan2_4_2b : groupOK es2b Binary73.E5T3.fs2_4 = true := by decide +kernel
theorem scan2_4_2c : groupOK es2c Binary73.E5T3.fs2_4 = true := by decide +kernel
theorem scan2_4_2d : groupOK es2d Binary73.E5T3.fs2_4 = true := by decide +kernel

theorem group2_4 : groupOK blocks.flatten Binary73.E5T3.fs2_4 = true :=
  join_blocks Binary73.E5T3.fs2_4 scan2_4_1a scan2_4_1b scan2_4_1c scan2_4_1d scan2_4_2a scan2_4_2b scan2_4_2c scan2_4_2d

theorem scan2_5_1a : groupOK es1a Binary73.E5T3.fs2_5 = true := by decide +kernel
theorem scan2_5_1b : groupOK es1b Binary73.E5T3.fs2_5 = true := by decide +kernel
theorem scan2_5_1c : groupOK es1c Binary73.E5T3.fs2_5 = true := by decide +kernel
theorem scan2_5_1d : groupOK es1d Binary73.E5T3.fs2_5 = true := by decide +kernel
theorem scan2_5_2a : groupOK es2a Binary73.E5T3.fs2_5 = true := by decide +kernel
theorem scan2_5_2b : groupOK es2b Binary73.E5T3.fs2_5 = true := by decide +kernel
theorem scan2_5_2c : groupOK es2c Binary73.E5T3.fs2_5 = true := by decide +kernel
theorem scan2_5_2d : groupOK es2d Binary73.E5T3.fs2_5 = true := by decide +kernel

theorem group2_5 : groupOK blocks.flatten Binary73.E5T3.fs2_5 = true :=
  join_blocks Binary73.E5T3.fs2_5 scan2_5_1a scan2_5_1b scan2_5_1c scan2_5_1d scan2_5_2a scan2_5_2b scan2_5_2c scan2_5_2d

theorem scan2_6_1a : groupOK es1a Binary73.E5T3.fs2_6 = true := by decide +kernel
theorem scan2_6_1b : groupOK es1b Binary73.E5T3.fs2_6 = true := by decide +kernel
theorem scan2_6_1c : groupOK es1c Binary73.E5T3.fs2_6 = true := by decide +kernel
theorem scan2_6_1d : groupOK es1d Binary73.E5T3.fs2_6 = true := by decide +kernel
theorem scan2_6_2a : groupOK es2a Binary73.E5T3.fs2_6 = true := by decide +kernel
theorem scan2_6_2b : groupOK es2b Binary73.E5T3.fs2_6 = true := by decide +kernel
theorem scan2_6_2c : groupOK es2c Binary73.E5T3.fs2_6 = true := by decide +kernel
theorem scan2_6_2d : groupOK es2d Binary73.E5T3.fs2_6 = true := by decide +kernel

theorem group2_6 : groupOK blocks.flatten Binary73.E5T3.fs2_6 = true :=
  join_blocks Binary73.E5T3.fs2_6 scan2_6_1a scan2_6_1b scan2_6_1c scan2_6_1d scan2_6_2a scan2_6_2b scan2_6_2c scan2_6_2d

theorem scan2_7_1a : groupOK es1a Binary73.E5T3.fs2_7 = true := by decide +kernel
theorem scan2_7_1b : groupOK es1b Binary73.E5T3.fs2_7 = true := by decide +kernel
theorem scan2_7_1c : groupOK es1c Binary73.E5T3.fs2_7 = true := by decide +kernel
theorem scan2_7_1d : groupOK es1d Binary73.E5T3.fs2_7 = true := by decide +kernel
theorem scan2_7_2a : groupOK es2a Binary73.E5T3.fs2_7 = true := by decide +kernel
theorem scan2_7_2b : groupOK es2b Binary73.E5T3.fs2_7 = true := by decide +kernel
theorem scan2_7_2c : groupOK es2c Binary73.E5T3.fs2_7 = true := by decide +kernel
theorem scan2_7_2d : groupOK es2d Binary73.E5T3.fs2_7 = true := by decide +kernel

theorem group2_7 : groupOK blocks.flatten Binary73.E5T3.fs2_7 = true :=
  join_blocks Binary73.E5T3.fs2_7 scan2_7_1a scan2_7_1b scan2_7_1c scan2_7_1d scan2_7_2a scan2_7_2b scan2_7_2c scan2_7_2d

#check Binary73.E6T2.scan2_4_1a
#check Binary73.E6T2.scan2_4_1b
#check Binary73.E6T2.scan2_4_1c
#check Binary73.E6T2.scan2_4_1d
#check Binary73.E6T2.scan2_4_2a
#check Binary73.E6T2.scan2_4_2b
#check Binary73.E6T2.scan2_4_2c
#check Binary73.E6T2.scan2_4_2d
#check Binary73.E6T2.group2_4
#check Binary73.E6T2.scan2_5_1a
#check Binary73.E6T2.scan2_5_1b
#check Binary73.E6T2.scan2_5_1c
#check Binary73.E6T2.scan2_5_1d
#check Binary73.E6T2.scan2_5_2a
#check Binary73.E6T2.scan2_5_2b
#check Binary73.E6T2.scan2_5_2c
#check Binary73.E6T2.scan2_5_2d
#check Binary73.E6T2.group2_5
#check Binary73.E6T2.scan2_6_1a
#check Binary73.E6T2.scan2_6_1b
#check Binary73.E6T2.scan2_6_1c
#check Binary73.E6T2.scan2_6_1d
#check Binary73.E6T2.scan2_6_2a
#check Binary73.E6T2.scan2_6_2b
#check Binary73.E6T2.scan2_6_2c
#check Binary73.E6T2.scan2_6_2d
#check Binary73.E6T2.group2_6
#check Binary73.E6T2.scan2_7_1a
#check Binary73.E6T2.scan2_7_1b
#check Binary73.E6T2.scan2_7_1c
#check Binary73.E6T2.scan2_7_1d
#check Binary73.E6T2.scan2_7_2a
#check Binary73.E6T2.scan2_7_2b
#check Binary73.E6T2.scan2_7_2c
#check Binary73.E6T2.scan2_7_2d
#check Binary73.E6T2.group2_7

#print axioms Binary73.E6T2.scan2_4_1a
#print axioms Binary73.E6T2.scan2_4_1b
#print axioms Binary73.E6T2.scan2_4_1c
#print axioms Binary73.E6T2.scan2_4_1d
#print axioms Binary73.E6T2.scan2_4_2a
#print axioms Binary73.E6T2.scan2_4_2b
#print axioms Binary73.E6T2.scan2_4_2c
#print axioms Binary73.E6T2.scan2_4_2d
#print axioms Binary73.E6T2.group2_4
#print axioms Binary73.E6T2.scan2_5_1a
#print axioms Binary73.E6T2.scan2_5_1b
#print axioms Binary73.E6T2.scan2_5_1c
#print axioms Binary73.E6T2.scan2_5_1d
#print axioms Binary73.E6T2.scan2_5_2a
#print axioms Binary73.E6T2.scan2_5_2b
#print axioms Binary73.E6T2.scan2_5_2c
#print axioms Binary73.E6T2.scan2_5_2d
#print axioms Binary73.E6T2.group2_5
#print axioms Binary73.E6T2.scan2_6_1a
#print axioms Binary73.E6T2.scan2_6_1b
#print axioms Binary73.E6T2.scan2_6_1c
#print axioms Binary73.E6T2.scan2_6_1d
#print axioms Binary73.E6T2.scan2_6_2a
#print axioms Binary73.E6T2.scan2_6_2b
#print axioms Binary73.E6T2.scan2_6_2c
#print axioms Binary73.E6T2.scan2_6_2d
#print axioms Binary73.E6T2.group2_6
#print axioms Binary73.E6T2.scan2_7_1a
#print axioms Binary73.E6T2.scan2_7_1b
#print axioms Binary73.E6T2.scan2_7_1c
#print axioms Binary73.E6T2.scan2_7_1d
#print axioms Binary73.E6T2.scan2_7_2a
#print axioms Binary73.E6T2.scan2_7_2b
#print axioms Binary73.E6T2.scan2_7_2c
#print axioms Binary73.E6T2.scan2_7_2d
#print axioms Binary73.E6T2.group2_7

end Binary73.E6T2
