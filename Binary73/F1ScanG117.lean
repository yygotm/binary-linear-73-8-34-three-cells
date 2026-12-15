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

theorem scan17_1a : groupOK es1a Binary73.F1E7.fs17 = true := by decide +kernel
theorem scan17_1b : groupOK es1b Binary73.F1E7.fs17 = true := by decide +kernel
theorem scan17_1c : groupOK es1c Binary73.F1E7.fs17 = true := by decide +kernel
theorem scan17_1d : groupOK es1d Binary73.F1E7.fs17 = true := by decide +kernel
theorem scan17_2a : groupOK es2a Binary73.F1E7.fs17 = true := by decide +kernel
theorem scan17_2b : groupOK es2b Binary73.F1E7.fs17 = true := by decide +kernel
theorem scan17_2c : groupOK es2c Binary73.F1E7.fs17 = true := by decide +kernel
theorem scan17_2d : groupOK es2d Binary73.F1E7.fs17 = true := by decide +kernel

theorem group17 : groupOK blocks.flatten Binary73.F1E7.fs17 = true :=
  join_blocks Binary73.F1E7.fs17 scan17_1a scan17_1b scan17_1c scan17_1d scan17_2a scan17_2b scan17_2c scan17_2d

theorem scan18_1a : groupOK es1a Binary73.F1E7.fs18 = true := by decide +kernel
theorem scan18_1b : groupOK es1b Binary73.F1E7.fs18 = true := by decide +kernel
theorem scan18_1c : groupOK es1c Binary73.F1E7.fs18 = true := by decide +kernel
theorem scan18_1d : groupOK es1d Binary73.F1E7.fs18 = true := by decide +kernel
theorem scan18_2a : groupOK es2a Binary73.F1E7.fs18 = true := by decide +kernel
theorem scan18_2b : groupOK es2b Binary73.F1E7.fs18 = true := by decide +kernel
theorem scan18_2c : groupOK es2c Binary73.F1E7.fs18 = true := by decide +kernel
theorem scan18_2d : groupOK es2d Binary73.F1E7.fs18 = true := by decide +kernel

theorem group18 : groupOK blocks.flatten Binary73.F1E7.fs18 = true :=
  join_blocks Binary73.F1E7.fs18 scan18_1a scan18_1b scan18_1c scan18_1d scan18_2a scan18_2b scan18_2c scan18_2d

theorem scan19_1a : groupOK es1a Binary73.F1E7.fs19 = true := by decide +kernel
theorem scan19_1b : groupOK es1b Binary73.F1E7.fs19 = true := by decide +kernel
theorem scan19_1c : groupOK es1c Binary73.F1E7.fs19 = true := by decide +kernel
theorem scan19_1d : groupOK es1d Binary73.F1E7.fs19 = true := by decide +kernel
theorem scan19_2a : groupOK es2a Binary73.F1E7.fs19 = true := by decide +kernel
theorem scan19_2b : groupOK es2b Binary73.F1E7.fs19 = true := by decide +kernel
theorem scan19_2c : groupOK es2c Binary73.F1E7.fs19 = true := by decide +kernel
theorem scan19_2d : groupOK es2d Binary73.F1E7.fs19 = true := by decide +kernel

theorem group19 : groupOK blocks.flatten Binary73.F1E7.fs19 = true :=
  join_blocks Binary73.F1E7.fs19 scan19_1a scan19_1b scan19_1c scan19_1d scan19_2a scan19_2b scan19_2c scan19_2d

theorem scan20_1a : groupOK es1a Binary73.F1E7.fs20 = true := by decide +kernel
theorem scan20_1b : groupOK es1b Binary73.F1E7.fs20 = true := by decide +kernel
theorem scan20_1c : groupOK es1c Binary73.F1E7.fs20 = true := by decide +kernel
theorem scan20_1d : groupOK es1d Binary73.F1E7.fs20 = true := by decide +kernel
theorem scan20_2a : groupOK es2a Binary73.F1E7.fs20 = true := by decide +kernel
theorem scan20_2b : groupOK es2b Binary73.F1E7.fs20 = true := by decide +kernel
theorem scan20_2c : groupOK es2c Binary73.F1E7.fs20 = true := by decide +kernel
theorem scan20_2d : groupOK es2d Binary73.F1E7.fs20 = true := by decide +kernel

theorem group20 : groupOK blocks.flatten Binary73.F1E7.fs20 = true :=
  join_blocks Binary73.F1E7.fs20 scan20_1a scan20_1b scan20_1c scan20_1d scan20_2a scan20_2b scan20_2c scan20_2d

#check Binary73.F1E6.scan17_1a
#check Binary73.F1E6.scan17_1b
#check Binary73.F1E6.scan17_1c
#check Binary73.F1E6.scan17_1d
#check Binary73.F1E6.scan17_2a
#check Binary73.F1E6.scan17_2b
#check Binary73.F1E6.scan17_2c
#check Binary73.F1E6.scan17_2d
#check Binary73.F1E6.group17
#check Binary73.F1E6.scan18_1a
#check Binary73.F1E6.scan18_1b
#check Binary73.F1E6.scan18_1c
#check Binary73.F1E6.scan18_1d
#check Binary73.F1E6.scan18_2a
#check Binary73.F1E6.scan18_2b
#check Binary73.F1E6.scan18_2c
#check Binary73.F1E6.scan18_2d
#check Binary73.F1E6.group18
#check Binary73.F1E6.scan19_1a
#check Binary73.F1E6.scan19_1b
#check Binary73.F1E6.scan19_1c
#check Binary73.F1E6.scan19_1d
#check Binary73.F1E6.scan19_2a
#check Binary73.F1E6.scan19_2b
#check Binary73.F1E6.scan19_2c
#check Binary73.F1E6.scan19_2d
#check Binary73.F1E6.group19
#check Binary73.F1E6.scan20_1a
#check Binary73.F1E6.scan20_1b
#check Binary73.F1E6.scan20_1c
#check Binary73.F1E6.scan20_1d
#check Binary73.F1E6.scan20_2a
#check Binary73.F1E6.scan20_2b
#check Binary73.F1E6.scan20_2c
#check Binary73.F1E6.scan20_2d
#check Binary73.F1E6.group20

#print axioms Binary73.F1E6.scan17_1a
#print axioms Binary73.F1E6.scan17_1b
#print axioms Binary73.F1E6.scan17_1c
#print axioms Binary73.F1E6.scan17_1d
#print axioms Binary73.F1E6.scan17_2a
#print axioms Binary73.F1E6.scan17_2b
#print axioms Binary73.F1E6.scan17_2c
#print axioms Binary73.F1E6.scan17_2d
#print axioms Binary73.F1E6.group17
#print axioms Binary73.F1E6.scan18_1a
#print axioms Binary73.F1E6.scan18_1b
#print axioms Binary73.F1E6.scan18_1c
#print axioms Binary73.F1E6.scan18_1d
#print axioms Binary73.F1E6.scan18_2a
#print axioms Binary73.F1E6.scan18_2b
#print axioms Binary73.F1E6.scan18_2c
#print axioms Binary73.F1E6.scan18_2d
#print axioms Binary73.F1E6.group18
#print axioms Binary73.F1E6.scan19_1a
#print axioms Binary73.F1E6.scan19_1b
#print axioms Binary73.F1E6.scan19_1c
#print axioms Binary73.F1E6.scan19_1d
#print axioms Binary73.F1E6.scan19_2a
#print axioms Binary73.F1E6.scan19_2b
#print axioms Binary73.F1E6.scan19_2c
#print axioms Binary73.F1E6.scan19_2d
#print axioms Binary73.F1E6.group19
#print axioms Binary73.F1E6.scan20_1a
#print axioms Binary73.F1E6.scan20_1b
#print axioms Binary73.F1E6.scan20_1c
#print axioms Binary73.F1E6.scan20_1d
#print axioms Binary73.F1E6.scan20_2a
#print axioms Binary73.F1E6.scan20_2b
#print axioms Binary73.F1E6.scan20_2c
#print axioms Binary73.F1E6.scan20_2d
#print axioms Binary73.F1E6.group20

end Binary73.F1E6
