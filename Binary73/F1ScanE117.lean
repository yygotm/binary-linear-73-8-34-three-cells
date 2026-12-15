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

theorem scan9_1a : groupOK es1a Binary73.F1E7.fs9 = true := by decide +kernel
theorem scan9_1b : groupOK es1b Binary73.F1E7.fs9 = true := by decide +kernel
theorem scan9_1c : groupOK es1c Binary73.F1E7.fs9 = true := by decide +kernel
theorem scan9_1d : groupOK es1d Binary73.F1E7.fs9 = true := by decide +kernel
theorem scan9_2a : groupOK es2a Binary73.F1E7.fs9 = true := by decide +kernel
theorem scan9_2b : groupOK es2b Binary73.F1E7.fs9 = true := by decide +kernel
theorem scan9_2c : groupOK es2c Binary73.F1E7.fs9 = true := by decide +kernel
theorem scan9_2d : groupOK es2d Binary73.F1E7.fs9 = true := by decide +kernel

theorem group9 : groupOK blocks.flatten Binary73.F1E7.fs9 = true :=
  join_blocks Binary73.F1E7.fs9 scan9_1a scan9_1b scan9_1c scan9_1d scan9_2a scan9_2b scan9_2c scan9_2d

theorem scan10_1a : groupOK es1a Binary73.F1E7.fs10 = true := by decide +kernel
theorem scan10_1b : groupOK es1b Binary73.F1E7.fs10 = true := by decide +kernel
theorem scan10_1c : groupOK es1c Binary73.F1E7.fs10 = true := by decide +kernel
theorem scan10_1d : groupOK es1d Binary73.F1E7.fs10 = true := by decide +kernel
theorem scan10_2a : groupOK es2a Binary73.F1E7.fs10 = true := by decide +kernel
theorem scan10_2b : groupOK es2b Binary73.F1E7.fs10 = true := by decide +kernel
theorem scan10_2c : groupOK es2c Binary73.F1E7.fs10 = true := by decide +kernel
theorem scan10_2d : groupOK es2d Binary73.F1E7.fs10 = true := by decide +kernel

theorem group10 : groupOK blocks.flatten Binary73.F1E7.fs10 = true :=
  join_blocks Binary73.F1E7.fs10 scan10_1a scan10_1b scan10_1c scan10_1d scan10_2a scan10_2b scan10_2c scan10_2d

theorem scan11_1a : groupOK es1a Binary73.F1E7.fs11 = true := by decide +kernel
theorem scan11_1b : groupOK es1b Binary73.F1E7.fs11 = true := by decide +kernel
theorem scan11_1c : groupOK es1c Binary73.F1E7.fs11 = true := by decide +kernel
theorem scan11_1d : groupOK es1d Binary73.F1E7.fs11 = true := by decide +kernel
theorem scan11_2a : groupOK es2a Binary73.F1E7.fs11 = true := by decide +kernel
theorem scan11_2b : groupOK es2b Binary73.F1E7.fs11 = true := by decide +kernel
theorem scan11_2c : groupOK es2c Binary73.F1E7.fs11 = true := by decide +kernel
theorem scan11_2d : groupOK es2d Binary73.F1E7.fs11 = true := by decide +kernel

theorem group11 : groupOK blocks.flatten Binary73.F1E7.fs11 = true :=
  join_blocks Binary73.F1E7.fs11 scan11_1a scan11_1b scan11_1c scan11_1d scan11_2a scan11_2b scan11_2c scan11_2d

theorem scan12_1a : groupOK es1a Binary73.F1E7.fs12 = true := by decide +kernel
theorem scan12_1b : groupOK es1b Binary73.F1E7.fs12 = true := by decide +kernel
theorem scan12_1c : groupOK es1c Binary73.F1E7.fs12 = true := by decide +kernel
theorem scan12_1d : groupOK es1d Binary73.F1E7.fs12 = true := by decide +kernel
theorem scan12_2a : groupOK es2a Binary73.F1E7.fs12 = true := by decide +kernel
theorem scan12_2b : groupOK es2b Binary73.F1E7.fs12 = true := by decide +kernel
theorem scan12_2c : groupOK es2c Binary73.F1E7.fs12 = true := by decide +kernel
theorem scan12_2d : groupOK es2d Binary73.F1E7.fs12 = true := by decide +kernel

theorem group12 : groupOK blocks.flatten Binary73.F1E7.fs12 = true :=
  join_blocks Binary73.F1E7.fs12 scan12_1a scan12_1b scan12_1c scan12_1d scan12_2a scan12_2b scan12_2c scan12_2d

#check Binary73.F1E6.scan9_1a
#check Binary73.F1E6.scan9_1b
#check Binary73.F1E6.scan9_1c
#check Binary73.F1E6.scan9_1d
#check Binary73.F1E6.scan9_2a
#check Binary73.F1E6.scan9_2b
#check Binary73.F1E6.scan9_2c
#check Binary73.F1E6.scan9_2d
#check Binary73.F1E6.group9
#check Binary73.F1E6.scan10_1a
#check Binary73.F1E6.scan10_1b
#check Binary73.F1E6.scan10_1c
#check Binary73.F1E6.scan10_1d
#check Binary73.F1E6.scan10_2a
#check Binary73.F1E6.scan10_2b
#check Binary73.F1E6.scan10_2c
#check Binary73.F1E6.scan10_2d
#check Binary73.F1E6.group10
#check Binary73.F1E6.scan11_1a
#check Binary73.F1E6.scan11_1b
#check Binary73.F1E6.scan11_1c
#check Binary73.F1E6.scan11_1d
#check Binary73.F1E6.scan11_2a
#check Binary73.F1E6.scan11_2b
#check Binary73.F1E6.scan11_2c
#check Binary73.F1E6.scan11_2d
#check Binary73.F1E6.group11
#check Binary73.F1E6.scan12_1a
#check Binary73.F1E6.scan12_1b
#check Binary73.F1E6.scan12_1c
#check Binary73.F1E6.scan12_1d
#check Binary73.F1E6.scan12_2a
#check Binary73.F1E6.scan12_2b
#check Binary73.F1E6.scan12_2c
#check Binary73.F1E6.scan12_2d
#check Binary73.F1E6.group12

#print axioms Binary73.F1E6.scan9_1a
#print axioms Binary73.F1E6.scan9_1b
#print axioms Binary73.F1E6.scan9_1c
#print axioms Binary73.F1E6.scan9_1d
#print axioms Binary73.F1E6.scan9_2a
#print axioms Binary73.F1E6.scan9_2b
#print axioms Binary73.F1E6.scan9_2c
#print axioms Binary73.F1E6.scan9_2d
#print axioms Binary73.F1E6.group9
#print axioms Binary73.F1E6.scan10_1a
#print axioms Binary73.F1E6.scan10_1b
#print axioms Binary73.F1E6.scan10_1c
#print axioms Binary73.F1E6.scan10_1d
#print axioms Binary73.F1E6.scan10_2a
#print axioms Binary73.F1E6.scan10_2b
#print axioms Binary73.F1E6.scan10_2c
#print axioms Binary73.F1E6.scan10_2d
#print axioms Binary73.F1E6.group10
#print axioms Binary73.F1E6.scan11_1a
#print axioms Binary73.F1E6.scan11_1b
#print axioms Binary73.F1E6.scan11_1c
#print axioms Binary73.F1E6.scan11_1d
#print axioms Binary73.F1E6.scan11_2a
#print axioms Binary73.F1E6.scan11_2b
#print axioms Binary73.F1E6.scan11_2c
#print axioms Binary73.F1E6.scan11_2d
#print axioms Binary73.F1E6.group11
#print axioms Binary73.F1E6.scan12_1a
#print axioms Binary73.F1E6.scan12_1b
#print axioms Binary73.F1E6.scan12_1c
#print axioms Binary73.F1E6.scan12_1d
#print axioms Binary73.F1E6.scan12_2a
#print axioms Binary73.F1E6.scan12_2b
#print axioms Binary73.F1E6.scan12_2c
#print axioms Binary73.F1E6.scan12_2d
#print axioms Binary73.F1E6.group12

end Binary73.F1E6
