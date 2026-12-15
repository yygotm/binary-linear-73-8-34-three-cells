import Binary73.F1Check116
import Binary73.F1ETable116
import Binary73.F1Tables113
import Binary73.F1TableA116
import Binary73.F1TableB116
import Binary73.F1TableC116
import Binary73.F1TableD116
import Binary73.F1TableE116
import Binary73.F1TableF116

namespace Binary73.F1E5
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem scan21_12a : groupOK es12a Binary73.F1E7.fs21 = true := by decide +kernel
theorem scan21_12b : groupOK es12b Binary73.F1E7.fs21 = true := by decide +kernel
theorem scan21_13a : groupOK es13a Binary73.F1E7.fs21 = true := by decide +kernel
theorem scan21_13b : groupOK es13b Binary73.F1E7.fs21 = true := by decide +kernel
theorem scan21_24a : groupOK es24a Binary73.F1E7.fs21 = true := by decide +kernel
theorem scan21_24b : groupOK es24b Binary73.F1E7.fs21 = true := by decide +kernel

theorem group21 : groupOK blocks.flatten Binary73.F1E7.fs21 = true :=
  join_blocks Binary73.F1E7.fs21 scan21_12a scan21_12b scan21_13a scan21_13b scan21_24a scan21_24b

theorem scan22_12a : groupOK es12a Binary73.F1E7.fs22 = true := by decide +kernel
theorem scan22_12b : groupOK es12b Binary73.F1E7.fs22 = true := by decide +kernel
theorem scan22_13a : groupOK es13a Binary73.F1E7.fs22 = true := by decide +kernel
theorem scan22_13b : groupOK es13b Binary73.F1E7.fs22 = true := by decide +kernel
theorem scan22_24a : groupOK es24a Binary73.F1E7.fs22 = true := by decide +kernel
theorem scan22_24b : groupOK es24b Binary73.F1E7.fs22 = true := by decide +kernel

theorem group22 : groupOK blocks.flatten Binary73.F1E7.fs22 = true :=
  join_blocks Binary73.F1E7.fs22 scan22_12a scan22_12b scan22_13a scan22_13b scan22_24a scan22_24b

theorem scan23_12a : groupOK es12a Binary73.F1E7.fs23 = true := by decide +kernel
theorem scan23_12b : groupOK es12b Binary73.F1E7.fs23 = true := by decide +kernel
theorem scan23_13a : groupOK es13a Binary73.F1E7.fs23 = true := by decide +kernel
theorem scan23_13b : groupOK es13b Binary73.F1E7.fs23 = true := by decide +kernel
theorem scan23_24a : groupOK es24a Binary73.F1E7.fs23 = true := by decide +kernel
theorem scan23_24b : groupOK es24b Binary73.F1E7.fs23 = true := by decide +kernel

theorem group23 : groupOK blocks.flatten Binary73.F1E7.fs23 = true :=
  join_blocks Binary73.F1E7.fs23 scan23_12a scan23_12b scan23_13a scan23_13b scan23_24a scan23_24b

theorem scan24_12a : groupOK es12a Binary73.F1E7.fs24 = true := by decide +kernel
theorem scan24_12b : groupOK es12b Binary73.F1E7.fs24 = true := by decide +kernel
theorem scan24_13a : groupOK es13a Binary73.F1E7.fs24 = true := by decide +kernel
theorem scan24_13b : groupOK es13b Binary73.F1E7.fs24 = true := by decide +kernel
theorem scan24_24a : groupOK es24a Binary73.F1E7.fs24 = true := by decide +kernel
theorem scan24_24b : groupOK es24b Binary73.F1E7.fs24 = true := by decide +kernel

theorem group24 : groupOK blocks.flatten Binary73.F1E7.fs24 = true :=
  join_blocks Binary73.F1E7.fs24 scan24_12a scan24_12b scan24_13a scan24_13b scan24_24a scan24_24b

#check Binary73.F1E5.scan21_12a
#check Binary73.F1E5.scan21_12b
#check Binary73.F1E5.scan21_13a
#check Binary73.F1E5.scan21_13b
#check Binary73.F1E5.scan21_24a
#check Binary73.F1E5.scan21_24b
#check Binary73.F1E5.group21
#check Binary73.F1E5.scan22_12a
#check Binary73.F1E5.scan22_12b
#check Binary73.F1E5.scan22_13a
#check Binary73.F1E5.scan22_13b
#check Binary73.F1E5.scan22_24a
#check Binary73.F1E5.scan22_24b
#check Binary73.F1E5.group22
#check Binary73.F1E5.scan23_12a
#check Binary73.F1E5.scan23_12b
#check Binary73.F1E5.scan23_13a
#check Binary73.F1E5.scan23_13b
#check Binary73.F1E5.scan23_24a
#check Binary73.F1E5.scan23_24b
#check Binary73.F1E5.group23
#check Binary73.F1E5.scan24_12a
#check Binary73.F1E5.scan24_12b
#check Binary73.F1E5.scan24_13a
#check Binary73.F1E5.scan24_13b
#check Binary73.F1E5.scan24_24a
#check Binary73.F1E5.scan24_24b
#check Binary73.F1E5.group24

#print axioms Binary73.F1E5.scan21_12a
#print axioms Binary73.F1E5.scan21_12b
#print axioms Binary73.F1E5.scan21_13a
#print axioms Binary73.F1E5.scan21_13b
#print axioms Binary73.F1E5.scan21_24a
#print axioms Binary73.F1E5.scan21_24b
#print axioms Binary73.F1E5.group21
#print axioms Binary73.F1E5.scan22_12a
#print axioms Binary73.F1E5.scan22_12b
#print axioms Binary73.F1E5.scan22_13a
#print axioms Binary73.F1E5.scan22_13b
#print axioms Binary73.F1E5.scan22_24a
#print axioms Binary73.F1E5.scan22_24b
#print axioms Binary73.F1E5.group22
#print axioms Binary73.F1E5.scan23_12a
#print axioms Binary73.F1E5.scan23_12b
#print axioms Binary73.F1E5.scan23_13a
#print axioms Binary73.F1E5.scan23_13b
#print axioms Binary73.F1E5.scan23_24a
#print axioms Binary73.F1E5.scan23_24b
#print axioms Binary73.F1E5.group23
#print axioms Binary73.F1E5.scan24_12a
#print axioms Binary73.F1E5.scan24_12b
#print axioms Binary73.F1E5.scan24_13a
#print axioms Binary73.F1E5.scan24_13b
#print axioms Binary73.F1E5.scan24_24a
#print axioms Binary73.F1E5.scan24_24b
#print axioms Binary73.F1E5.group24

end Binary73.F1E5
