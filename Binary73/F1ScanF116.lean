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

theorem scan13_12a : groupOK es12a Binary73.F1E7.fs13 = true := by decide +kernel
theorem scan13_12b : groupOK es12b Binary73.F1E7.fs13 = true := by decide +kernel
theorem scan13_13a : groupOK es13a Binary73.F1E7.fs13 = true := by decide +kernel
theorem scan13_13b : groupOK es13b Binary73.F1E7.fs13 = true := by decide +kernel
theorem scan13_24a : groupOK es24a Binary73.F1E7.fs13 = true := by decide +kernel
theorem scan13_24b : groupOK es24b Binary73.F1E7.fs13 = true := by decide +kernel

theorem group13 : groupOK blocks.flatten Binary73.F1E7.fs13 = true :=
  join_blocks Binary73.F1E7.fs13 scan13_12a scan13_12b scan13_13a scan13_13b scan13_24a scan13_24b

theorem scan14_12a : groupOK es12a Binary73.F1E7.fs14 = true := by decide +kernel
theorem scan14_12b : groupOK es12b Binary73.F1E7.fs14 = true := by decide +kernel
theorem scan14_13a : groupOK es13a Binary73.F1E7.fs14 = true := by decide +kernel
theorem scan14_13b : groupOK es13b Binary73.F1E7.fs14 = true := by decide +kernel
theorem scan14_24a : groupOK es24a Binary73.F1E7.fs14 = true := by decide +kernel
theorem scan14_24b : groupOK es24b Binary73.F1E7.fs14 = true := by decide +kernel

theorem group14 : groupOK blocks.flatten Binary73.F1E7.fs14 = true :=
  join_blocks Binary73.F1E7.fs14 scan14_12a scan14_12b scan14_13a scan14_13b scan14_24a scan14_24b

theorem scan15_12a : groupOK es12a Binary73.F1E7.fs15 = true := by decide +kernel
theorem scan15_12b : groupOK es12b Binary73.F1E7.fs15 = true := by decide +kernel
theorem scan15_13a : groupOK es13a Binary73.F1E7.fs15 = true := by decide +kernel
theorem scan15_13b : groupOK es13b Binary73.F1E7.fs15 = true := by decide +kernel
theorem scan15_24a : groupOK es24a Binary73.F1E7.fs15 = true := by decide +kernel
theorem scan15_24b : groupOK es24b Binary73.F1E7.fs15 = true := by decide +kernel

theorem group15 : groupOK blocks.flatten Binary73.F1E7.fs15 = true :=
  join_blocks Binary73.F1E7.fs15 scan15_12a scan15_12b scan15_13a scan15_13b scan15_24a scan15_24b

theorem scan16_12a : groupOK es12a Binary73.F1E7.fs16 = true := by decide +kernel
theorem scan16_12b : groupOK es12b Binary73.F1E7.fs16 = true := by decide +kernel
theorem scan16_13a : groupOK es13a Binary73.F1E7.fs16 = true := by decide +kernel
theorem scan16_13b : groupOK es13b Binary73.F1E7.fs16 = true := by decide +kernel
theorem scan16_24a : groupOK es24a Binary73.F1E7.fs16 = true := by decide +kernel
theorem scan16_24b : groupOK es24b Binary73.F1E7.fs16 = true := by decide +kernel

theorem group16 : groupOK blocks.flatten Binary73.F1E7.fs16 = true :=
  join_blocks Binary73.F1E7.fs16 scan16_12a scan16_12b scan16_13a scan16_13b scan16_24a scan16_24b

#check Binary73.F1E5.scan13_12a
#check Binary73.F1E5.scan13_12b
#check Binary73.F1E5.scan13_13a
#check Binary73.F1E5.scan13_13b
#check Binary73.F1E5.scan13_24a
#check Binary73.F1E5.scan13_24b
#check Binary73.F1E5.group13
#check Binary73.F1E5.scan14_12a
#check Binary73.F1E5.scan14_12b
#check Binary73.F1E5.scan14_13a
#check Binary73.F1E5.scan14_13b
#check Binary73.F1E5.scan14_24a
#check Binary73.F1E5.scan14_24b
#check Binary73.F1E5.group14
#check Binary73.F1E5.scan15_12a
#check Binary73.F1E5.scan15_12b
#check Binary73.F1E5.scan15_13a
#check Binary73.F1E5.scan15_13b
#check Binary73.F1E5.scan15_24a
#check Binary73.F1E5.scan15_24b
#check Binary73.F1E5.group15
#check Binary73.F1E5.scan16_12a
#check Binary73.F1E5.scan16_12b
#check Binary73.F1E5.scan16_13a
#check Binary73.F1E5.scan16_13b
#check Binary73.F1E5.scan16_24a
#check Binary73.F1E5.scan16_24b
#check Binary73.F1E5.group16

#print axioms Binary73.F1E5.scan13_12a
#print axioms Binary73.F1E5.scan13_12b
#print axioms Binary73.F1E5.scan13_13a
#print axioms Binary73.F1E5.scan13_13b
#print axioms Binary73.F1E5.scan13_24a
#print axioms Binary73.F1E5.scan13_24b
#print axioms Binary73.F1E5.group13
#print axioms Binary73.F1E5.scan14_12a
#print axioms Binary73.F1E5.scan14_12b
#print axioms Binary73.F1E5.scan14_13a
#print axioms Binary73.F1E5.scan14_13b
#print axioms Binary73.F1E5.scan14_24a
#print axioms Binary73.F1E5.scan14_24b
#print axioms Binary73.F1E5.group14
#print axioms Binary73.F1E5.scan15_12a
#print axioms Binary73.F1E5.scan15_12b
#print axioms Binary73.F1E5.scan15_13a
#print axioms Binary73.F1E5.scan15_13b
#print axioms Binary73.F1E5.scan15_24a
#print axioms Binary73.F1E5.scan15_24b
#print axioms Binary73.F1E5.group15
#print axioms Binary73.F1E5.scan16_12a
#print axioms Binary73.F1E5.scan16_12b
#print axioms Binary73.F1E5.scan16_13a
#print axioms Binary73.F1E5.scan16_13b
#print axioms Binary73.F1E5.scan16_24a
#print axioms Binary73.F1E5.scan16_24b
#print axioms Binary73.F1E5.group16

end Binary73.F1E5
