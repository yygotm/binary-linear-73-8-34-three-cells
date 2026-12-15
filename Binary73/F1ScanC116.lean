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

theorem scan1_12a : groupOK es12a Binary73.F1E7.fs1 = true := by decide +kernel
theorem scan1_12b : groupOK es12b Binary73.F1E7.fs1 = true := by decide +kernel
theorem scan1_13a : groupOK es13a Binary73.F1E7.fs1 = true := by decide +kernel
theorem scan1_13b : groupOK es13b Binary73.F1E7.fs1 = true := by decide +kernel
theorem scan1_24a : groupOK es24a Binary73.F1E7.fs1 = true := by decide +kernel
theorem scan1_24b : groupOK es24b Binary73.F1E7.fs1 = true := by decide +kernel

theorem group1 : groupOK blocks.flatten Binary73.F1E7.fs1 = true :=
  join_blocks Binary73.F1E7.fs1 scan1_12a scan1_12b scan1_13a scan1_13b scan1_24a scan1_24b

theorem scan2_12a : groupOK es12a Binary73.F1E7.fs2 = true := by decide +kernel
theorem scan2_12b : groupOK es12b Binary73.F1E7.fs2 = true := by decide +kernel
theorem scan2_13a : groupOK es13a Binary73.F1E7.fs2 = true := by decide +kernel
theorem scan2_13b : groupOK es13b Binary73.F1E7.fs2 = true := by decide +kernel
theorem scan2_24a : groupOK es24a Binary73.F1E7.fs2 = true := by decide +kernel
theorem scan2_24b : groupOK es24b Binary73.F1E7.fs2 = true := by decide +kernel

theorem group2 : groupOK blocks.flatten Binary73.F1E7.fs2 = true :=
  join_blocks Binary73.F1E7.fs2 scan2_12a scan2_12b scan2_13a scan2_13b scan2_24a scan2_24b

theorem scan3_12a : groupOK es12a Binary73.F1E7.fs3 = true := by decide +kernel
theorem scan3_12b : groupOK es12b Binary73.F1E7.fs3 = true := by decide +kernel
theorem scan3_13a : groupOK es13a Binary73.F1E7.fs3 = true := by decide +kernel
theorem scan3_13b : groupOK es13b Binary73.F1E7.fs3 = true := by decide +kernel
theorem scan3_24a : groupOK es24a Binary73.F1E7.fs3 = true := by decide +kernel
theorem scan3_24b : groupOK es24b Binary73.F1E7.fs3 = true := by decide +kernel

theorem group3 : groupOK blocks.flatten Binary73.F1E7.fs3 = true :=
  join_blocks Binary73.F1E7.fs3 scan3_12a scan3_12b scan3_13a scan3_13b scan3_24a scan3_24b

theorem scan4_12a : groupOK es12a Binary73.F1E7.fs4 = true := by decide +kernel
theorem scan4_12b : groupOK es12b Binary73.F1E7.fs4 = true := by decide +kernel
theorem scan4_13a : groupOK es13a Binary73.F1E7.fs4 = true := by decide +kernel
theorem scan4_13b : groupOK es13b Binary73.F1E7.fs4 = true := by decide +kernel
theorem scan4_24a : groupOK es24a Binary73.F1E7.fs4 = true := by decide +kernel
theorem scan4_24b : groupOK es24b Binary73.F1E7.fs4 = true := by decide +kernel

theorem group4 : groupOK blocks.flatten Binary73.F1E7.fs4 = true :=
  join_blocks Binary73.F1E7.fs4 scan4_12a scan4_12b scan4_13a scan4_13b scan4_24a scan4_24b

#check Binary73.F1E5.scan1_12a
#check Binary73.F1E5.scan1_12b
#check Binary73.F1E5.scan1_13a
#check Binary73.F1E5.scan1_13b
#check Binary73.F1E5.scan1_24a
#check Binary73.F1E5.scan1_24b
#check Binary73.F1E5.group1
#check Binary73.F1E5.scan2_12a
#check Binary73.F1E5.scan2_12b
#check Binary73.F1E5.scan2_13a
#check Binary73.F1E5.scan2_13b
#check Binary73.F1E5.scan2_24a
#check Binary73.F1E5.scan2_24b
#check Binary73.F1E5.group2
#check Binary73.F1E5.scan3_12a
#check Binary73.F1E5.scan3_12b
#check Binary73.F1E5.scan3_13a
#check Binary73.F1E5.scan3_13b
#check Binary73.F1E5.scan3_24a
#check Binary73.F1E5.scan3_24b
#check Binary73.F1E5.group3
#check Binary73.F1E5.scan4_12a
#check Binary73.F1E5.scan4_12b
#check Binary73.F1E5.scan4_13a
#check Binary73.F1E5.scan4_13b
#check Binary73.F1E5.scan4_24a
#check Binary73.F1E5.scan4_24b
#check Binary73.F1E5.group4

#print axioms Binary73.F1E5.scan1_12a
#print axioms Binary73.F1E5.scan1_12b
#print axioms Binary73.F1E5.scan1_13a
#print axioms Binary73.F1E5.scan1_13b
#print axioms Binary73.F1E5.scan1_24a
#print axioms Binary73.F1E5.scan1_24b
#print axioms Binary73.F1E5.group1
#print axioms Binary73.F1E5.scan2_12a
#print axioms Binary73.F1E5.scan2_12b
#print axioms Binary73.F1E5.scan2_13a
#print axioms Binary73.F1E5.scan2_13b
#print axioms Binary73.F1E5.scan2_24a
#print axioms Binary73.F1E5.scan2_24b
#print axioms Binary73.F1E5.group2
#print axioms Binary73.F1E5.scan3_12a
#print axioms Binary73.F1E5.scan3_12b
#print axioms Binary73.F1E5.scan3_13a
#print axioms Binary73.F1E5.scan3_13b
#print axioms Binary73.F1E5.scan3_24a
#print axioms Binary73.F1E5.scan3_24b
#print axioms Binary73.F1E5.group3
#print axioms Binary73.F1E5.scan4_12a
#print axioms Binary73.F1E5.scan4_12b
#print axioms Binary73.F1E5.scan4_13a
#print axioms Binary73.F1E5.scan4_13b
#print axioms Binary73.F1E5.scan4_24a
#print axioms Binary73.F1E5.scan4_24b
#print axioms Binary73.F1E5.group4

end Binary73.F1E5
