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

theorem scan5_1a : groupOK es1a Binary73.F1E7.fs5 = true := by decide +kernel
theorem scan5_1b : groupOK es1b Binary73.F1E7.fs5 = true := by decide +kernel
theorem scan5_1c : groupOK es1c Binary73.F1E7.fs5 = true := by decide +kernel
theorem scan5_1d : groupOK es1d Binary73.F1E7.fs5 = true := by decide +kernel
theorem scan5_2a : groupOK es2a Binary73.F1E7.fs5 = true := by decide +kernel
theorem scan5_2b : groupOK es2b Binary73.F1E7.fs5 = true := by decide +kernel
theorem scan5_2c : groupOK es2c Binary73.F1E7.fs5 = true := by decide +kernel
theorem scan5_2d : groupOK es2d Binary73.F1E7.fs5 = true := by decide +kernel

theorem group5 : groupOK blocks.flatten Binary73.F1E7.fs5 = true :=
  join_blocks Binary73.F1E7.fs5 scan5_1a scan5_1b scan5_1c scan5_1d scan5_2a scan5_2b scan5_2c scan5_2d

theorem scan6_1a : groupOK es1a Binary73.F1E7.fs6 = true := by decide +kernel
theorem scan6_1b : groupOK es1b Binary73.F1E7.fs6 = true := by decide +kernel
theorem scan6_1c : groupOK es1c Binary73.F1E7.fs6 = true := by decide +kernel
theorem scan6_1d : groupOK es1d Binary73.F1E7.fs6 = true := by decide +kernel
theorem scan6_2a : groupOK es2a Binary73.F1E7.fs6 = true := by decide +kernel
theorem scan6_2b : groupOK es2b Binary73.F1E7.fs6 = true := by decide +kernel
theorem scan6_2c : groupOK es2c Binary73.F1E7.fs6 = true := by decide +kernel
theorem scan6_2d : groupOK es2d Binary73.F1E7.fs6 = true := by decide +kernel

theorem group6 : groupOK blocks.flatten Binary73.F1E7.fs6 = true :=
  join_blocks Binary73.F1E7.fs6 scan6_1a scan6_1b scan6_1c scan6_1d scan6_2a scan6_2b scan6_2c scan6_2d

theorem scan7_1a : groupOK es1a Binary73.F1E7.fs7 = true := by decide +kernel
theorem scan7_1b : groupOK es1b Binary73.F1E7.fs7 = true := by decide +kernel
theorem scan7_1c : groupOK es1c Binary73.F1E7.fs7 = true := by decide +kernel
theorem scan7_1d : groupOK es1d Binary73.F1E7.fs7 = true := by decide +kernel
theorem scan7_2a : groupOK es2a Binary73.F1E7.fs7 = true := by decide +kernel
theorem scan7_2b : groupOK es2b Binary73.F1E7.fs7 = true := by decide +kernel
theorem scan7_2c : groupOK es2c Binary73.F1E7.fs7 = true := by decide +kernel
theorem scan7_2d : groupOK es2d Binary73.F1E7.fs7 = true := by decide +kernel

theorem group7 : groupOK blocks.flatten Binary73.F1E7.fs7 = true :=
  join_blocks Binary73.F1E7.fs7 scan7_1a scan7_1b scan7_1c scan7_1d scan7_2a scan7_2b scan7_2c scan7_2d

theorem scan8_1a : groupOK es1a Binary73.F1E7.fs8 = true := by decide +kernel
theorem scan8_1b : groupOK es1b Binary73.F1E7.fs8 = true := by decide +kernel
theorem scan8_1c : groupOK es1c Binary73.F1E7.fs8 = true := by decide +kernel
theorem scan8_1d : groupOK es1d Binary73.F1E7.fs8 = true := by decide +kernel
theorem scan8_2a : groupOK es2a Binary73.F1E7.fs8 = true := by decide +kernel
theorem scan8_2b : groupOK es2b Binary73.F1E7.fs8 = true := by decide +kernel
theorem scan8_2c : groupOK es2c Binary73.F1E7.fs8 = true := by decide +kernel
theorem scan8_2d : groupOK es2d Binary73.F1E7.fs8 = true := by decide +kernel

theorem group8 : groupOK blocks.flatten Binary73.F1E7.fs8 = true :=
  join_blocks Binary73.F1E7.fs8 scan8_1a scan8_1b scan8_1c scan8_1d scan8_2a scan8_2b scan8_2c scan8_2d

#check Binary73.F1E6.scan5_1a
#check Binary73.F1E6.scan5_1b
#check Binary73.F1E6.scan5_1c
#check Binary73.F1E6.scan5_1d
#check Binary73.F1E6.scan5_2a
#check Binary73.F1E6.scan5_2b
#check Binary73.F1E6.scan5_2c
#check Binary73.F1E6.scan5_2d
#check Binary73.F1E6.group5
#check Binary73.F1E6.scan6_1a
#check Binary73.F1E6.scan6_1b
#check Binary73.F1E6.scan6_1c
#check Binary73.F1E6.scan6_1d
#check Binary73.F1E6.scan6_2a
#check Binary73.F1E6.scan6_2b
#check Binary73.F1E6.scan6_2c
#check Binary73.F1E6.scan6_2d
#check Binary73.F1E6.group6
#check Binary73.F1E6.scan7_1a
#check Binary73.F1E6.scan7_1b
#check Binary73.F1E6.scan7_1c
#check Binary73.F1E6.scan7_1d
#check Binary73.F1E6.scan7_2a
#check Binary73.F1E6.scan7_2b
#check Binary73.F1E6.scan7_2c
#check Binary73.F1E6.scan7_2d
#check Binary73.F1E6.group7
#check Binary73.F1E6.scan8_1a
#check Binary73.F1E6.scan8_1b
#check Binary73.F1E6.scan8_1c
#check Binary73.F1E6.scan8_1d
#check Binary73.F1E6.scan8_2a
#check Binary73.F1E6.scan8_2b
#check Binary73.F1E6.scan8_2c
#check Binary73.F1E6.scan8_2d
#check Binary73.F1E6.group8

#print axioms Binary73.F1E6.scan5_1a
#print axioms Binary73.F1E6.scan5_1b
#print axioms Binary73.F1E6.scan5_1c
#print axioms Binary73.F1E6.scan5_1d
#print axioms Binary73.F1E6.scan5_2a
#print axioms Binary73.F1E6.scan5_2b
#print axioms Binary73.F1E6.scan5_2c
#print axioms Binary73.F1E6.scan5_2d
#print axioms Binary73.F1E6.group5
#print axioms Binary73.F1E6.scan6_1a
#print axioms Binary73.F1E6.scan6_1b
#print axioms Binary73.F1E6.scan6_1c
#print axioms Binary73.F1E6.scan6_1d
#print axioms Binary73.F1E6.scan6_2a
#print axioms Binary73.F1E6.scan6_2b
#print axioms Binary73.F1E6.scan6_2c
#print axioms Binary73.F1E6.scan6_2d
#print axioms Binary73.F1E6.group6
#print axioms Binary73.F1E6.scan7_1a
#print axioms Binary73.F1E6.scan7_1b
#print axioms Binary73.F1E6.scan7_1c
#print axioms Binary73.F1E6.scan7_1d
#print axioms Binary73.F1E6.scan7_2a
#print axioms Binary73.F1E6.scan7_2b
#print axioms Binary73.F1E6.scan7_2c
#print axioms Binary73.F1E6.scan7_2d
#print axioms Binary73.F1E6.group7
#print axioms Binary73.F1E6.scan8_1a
#print axioms Binary73.F1E6.scan8_1b
#print axioms Binary73.F1E6.scan8_1c
#print axioms Binary73.F1E6.scan8_1d
#print axioms Binary73.F1E6.scan8_2a
#print axioms Binary73.F1E6.scan8_2b
#print axioms Binary73.F1E6.scan8_2c
#print axioms Binary73.F1E6.scan8_2d
#print axioms Binary73.F1E6.group8

end Binary73.F1E6
