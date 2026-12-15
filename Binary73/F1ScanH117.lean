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

theorem scan21_1a : groupOK es1a Binary73.F1E7.fs21 = true := by decide +kernel
theorem scan21_1b : groupOK es1b Binary73.F1E7.fs21 = true := by decide +kernel
theorem scan21_1c : groupOK es1c Binary73.F1E7.fs21 = true := by decide +kernel
theorem scan21_1d : groupOK es1d Binary73.F1E7.fs21 = true := by decide +kernel
theorem scan21_2a : groupOK es2a Binary73.F1E7.fs21 = true := by decide +kernel
theorem scan21_2b : groupOK es2b Binary73.F1E7.fs21 = true := by decide +kernel
theorem scan21_2c : groupOK es2c Binary73.F1E7.fs21 = true := by decide +kernel
theorem scan21_2d : groupOK es2d Binary73.F1E7.fs21 = true := by decide +kernel

theorem group21 : groupOK blocks.flatten Binary73.F1E7.fs21 = true :=
  join_blocks Binary73.F1E7.fs21 scan21_1a scan21_1b scan21_1c scan21_1d scan21_2a scan21_2b scan21_2c scan21_2d

theorem scan22_1a : groupOK es1a Binary73.F1E7.fs22 = true := by decide +kernel
theorem scan22_1b : groupOK es1b Binary73.F1E7.fs22 = true := by decide +kernel
theorem scan22_1c : groupOK es1c Binary73.F1E7.fs22 = true := by decide +kernel
theorem scan22_1d : groupOK es1d Binary73.F1E7.fs22 = true := by decide +kernel
theorem scan22_2a : groupOK es2a Binary73.F1E7.fs22 = true := by decide +kernel
theorem scan22_2b : groupOK es2b Binary73.F1E7.fs22 = true := by decide +kernel
theorem scan22_2c : groupOK es2c Binary73.F1E7.fs22 = true := by decide +kernel
theorem scan22_2d : groupOK es2d Binary73.F1E7.fs22 = true := by decide +kernel

theorem group22 : groupOK blocks.flatten Binary73.F1E7.fs22 = true :=
  join_blocks Binary73.F1E7.fs22 scan22_1a scan22_1b scan22_1c scan22_1d scan22_2a scan22_2b scan22_2c scan22_2d

theorem scan23_1a : groupOK es1a Binary73.F1E7.fs23 = true := by decide +kernel
theorem scan23_1b : groupOK es1b Binary73.F1E7.fs23 = true := by decide +kernel
theorem scan23_1c : groupOK es1c Binary73.F1E7.fs23 = true := by decide +kernel
theorem scan23_1d : groupOK es1d Binary73.F1E7.fs23 = true := by decide +kernel
theorem scan23_2a : groupOK es2a Binary73.F1E7.fs23 = true := by decide +kernel
theorem scan23_2b : groupOK es2b Binary73.F1E7.fs23 = true := by decide +kernel
theorem scan23_2c : groupOK es2c Binary73.F1E7.fs23 = true := by decide +kernel
theorem scan23_2d : groupOK es2d Binary73.F1E7.fs23 = true := by decide +kernel

theorem group23 : groupOK blocks.flatten Binary73.F1E7.fs23 = true :=
  join_blocks Binary73.F1E7.fs23 scan23_1a scan23_1b scan23_1c scan23_1d scan23_2a scan23_2b scan23_2c scan23_2d

theorem scan24_1a : groupOK es1a Binary73.F1E7.fs24 = true := by decide +kernel
theorem scan24_1b : groupOK es1b Binary73.F1E7.fs24 = true := by decide +kernel
theorem scan24_1c : groupOK es1c Binary73.F1E7.fs24 = true := by decide +kernel
theorem scan24_1d : groupOK es1d Binary73.F1E7.fs24 = true := by decide +kernel
theorem scan24_2a : groupOK es2a Binary73.F1E7.fs24 = true := by decide +kernel
theorem scan24_2b : groupOK es2b Binary73.F1E7.fs24 = true := by decide +kernel
theorem scan24_2c : groupOK es2c Binary73.F1E7.fs24 = true := by decide +kernel
theorem scan24_2d : groupOK es2d Binary73.F1E7.fs24 = true := by decide +kernel

theorem group24 : groupOK blocks.flatten Binary73.F1E7.fs24 = true :=
  join_blocks Binary73.F1E7.fs24 scan24_1a scan24_1b scan24_1c scan24_1d scan24_2a scan24_2b scan24_2c scan24_2d

#check Binary73.F1E6.scan21_1a
#check Binary73.F1E6.scan21_1b
#check Binary73.F1E6.scan21_1c
#check Binary73.F1E6.scan21_1d
#check Binary73.F1E6.scan21_2a
#check Binary73.F1E6.scan21_2b
#check Binary73.F1E6.scan21_2c
#check Binary73.F1E6.scan21_2d
#check Binary73.F1E6.group21
#check Binary73.F1E6.scan22_1a
#check Binary73.F1E6.scan22_1b
#check Binary73.F1E6.scan22_1c
#check Binary73.F1E6.scan22_1d
#check Binary73.F1E6.scan22_2a
#check Binary73.F1E6.scan22_2b
#check Binary73.F1E6.scan22_2c
#check Binary73.F1E6.scan22_2d
#check Binary73.F1E6.group22
#check Binary73.F1E6.scan23_1a
#check Binary73.F1E6.scan23_1b
#check Binary73.F1E6.scan23_1c
#check Binary73.F1E6.scan23_1d
#check Binary73.F1E6.scan23_2a
#check Binary73.F1E6.scan23_2b
#check Binary73.F1E6.scan23_2c
#check Binary73.F1E6.scan23_2d
#check Binary73.F1E6.group23
#check Binary73.F1E6.scan24_1a
#check Binary73.F1E6.scan24_1b
#check Binary73.F1E6.scan24_1c
#check Binary73.F1E6.scan24_1d
#check Binary73.F1E6.scan24_2a
#check Binary73.F1E6.scan24_2b
#check Binary73.F1E6.scan24_2c
#check Binary73.F1E6.scan24_2d
#check Binary73.F1E6.group24

#print axioms Binary73.F1E6.scan21_1a
#print axioms Binary73.F1E6.scan21_1b
#print axioms Binary73.F1E6.scan21_1c
#print axioms Binary73.F1E6.scan21_1d
#print axioms Binary73.F1E6.scan21_2a
#print axioms Binary73.F1E6.scan21_2b
#print axioms Binary73.F1E6.scan21_2c
#print axioms Binary73.F1E6.scan21_2d
#print axioms Binary73.F1E6.group21
#print axioms Binary73.F1E6.scan22_1a
#print axioms Binary73.F1E6.scan22_1b
#print axioms Binary73.F1E6.scan22_1c
#print axioms Binary73.F1E6.scan22_1d
#print axioms Binary73.F1E6.scan22_2a
#print axioms Binary73.F1E6.scan22_2b
#print axioms Binary73.F1E6.scan22_2c
#print axioms Binary73.F1E6.scan22_2d
#print axioms Binary73.F1E6.group22
#print axioms Binary73.F1E6.scan23_1a
#print axioms Binary73.F1E6.scan23_1b
#print axioms Binary73.F1E6.scan23_1c
#print axioms Binary73.F1E6.scan23_1d
#print axioms Binary73.F1E6.scan23_2a
#print axioms Binary73.F1E6.scan23_2b
#print axioms Binary73.F1E6.scan23_2c
#print axioms Binary73.F1E6.scan23_2d
#print axioms Binary73.F1E6.group23
#print axioms Binary73.F1E6.scan24_1a
#print axioms Binary73.F1E6.scan24_1b
#print axioms Binary73.F1E6.scan24_1c
#print axioms Binary73.F1E6.scan24_1d
#print axioms Binary73.F1E6.scan24_2a
#print axioms Binary73.F1E6.scan24_2b
#print axioms Binary73.F1E6.scan24_2c
#print axioms Binary73.F1E6.scan24_2d
#print axioms Binary73.F1E6.group24

end Binary73.F1E6
