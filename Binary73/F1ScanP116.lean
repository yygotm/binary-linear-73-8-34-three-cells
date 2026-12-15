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

theorem scan54_12a : groupOK es12a Binary73.F1E7.fs54 = true := by decide +kernel
theorem scan54_12b : groupOK es12b Binary73.F1E7.fs54 = true := by decide +kernel
theorem scan54_13a : groupOK es13a Binary73.F1E7.fs54 = true := by decide +kernel
theorem scan54_13b : groupOK es13b Binary73.F1E7.fs54 = true := by decide +kernel
theorem scan54_24a : groupOK es24a Binary73.F1E7.fs54 = true := by decide +kernel
theorem scan54_24b : groupOK es24b Binary73.F1E7.fs54 = true := by decide +kernel

theorem group54 : groupOK blocks.flatten Binary73.F1E7.fs54 = true :=
  join_blocks Binary73.F1E7.fs54 scan54_12a scan54_12b scan54_13a scan54_13b scan54_24a scan54_24b

theorem scan55_12a : groupOK es12a Binary73.F1E7.fs55 = true := by decide +kernel
theorem scan55_12b : groupOK es12b Binary73.F1E7.fs55 = true := by decide +kernel
theorem scan55_13a : groupOK es13a Binary73.F1E7.fs55 = true := by decide +kernel
theorem scan55_13b : groupOK es13b Binary73.F1E7.fs55 = true := by decide +kernel
theorem scan55_24a : groupOK es24a Binary73.F1E7.fs55 = true := by decide +kernel
theorem scan55_24b : groupOK es24b Binary73.F1E7.fs55 = true := by decide +kernel

theorem group55 : groupOK blocks.flatten Binary73.F1E7.fs55 = true :=
  join_blocks Binary73.F1E7.fs55 scan55_12a scan55_12b scan55_13a scan55_13b scan55_24a scan55_24b

theorem scan56_12a : groupOK es12a Binary73.F1E7.fs56 = true := by decide +kernel
theorem scan56_12b : groupOK es12b Binary73.F1E7.fs56 = true := by decide +kernel
theorem scan56_13a : groupOK es13a Binary73.F1E7.fs56 = true := by decide +kernel
theorem scan56_13b : groupOK es13b Binary73.F1E7.fs56 = true := by decide +kernel
theorem scan56_24a : groupOK es24a Binary73.F1E7.fs56 = true := by decide +kernel
theorem scan56_24b : groupOK es24b Binary73.F1E7.fs56 = true := by decide +kernel

theorem group56 : groupOK blocks.flatten Binary73.F1E7.fs56 = true :=
  join_blocks Binary73.F1E7.fs56 scan56_12a scan56_12b scan56_13a scan56_13b scan56_24a scan56_24b

theorem scan57_12a : groupOK es12a Binary73.F1E7.fs57 = true := by decide +kernel
theorem scan57_12b : groupOK es12b Binary73.F1E7.fs57 = true := by decide +kernel
theorem scan57_13a : groupOK es13a Binary73.F1E7.fs57 = true := by decide +kernel
theorem scan57_13b : groupOK es13b Binary73.F1E7.fs57 = true := by decide +kernel
theorem scan57_24a : groupOK es24a Binary73.F1E7.fs57 = true := by decide +kernel
theorem scan57_24b : groupOK es24b Binary73.F1E7.fs57 = true := by decide +kernel

theorem group57 : groupOK blocks.flatten Binary73.F1E7.fs57 = true :=
  join_blocks Binary73.F1E7.fs57 scan57_12a scan57_12b scan57_13a scan57_13b scan57_24a scan57_24b

#check Binary73.F1E5.scan54_12a
#check Binary73.F1E5.scan54_12b
#check Binary73.F1E5.scan54_13a
#check Binary73.F1E5.scan54_13b
#check Binary73.F1E5.scan54_24a
#check Binary73.F1E5.scan54_24b
#check Binary73.F1E5.group54
#check Binary73.F1E5.scan55_12a
#check Binary73.F1E5.scan55_12b
#check Binary73.F1E5.scan55_13a
#check Binary73.F1E5.scan55_13b
#check Binary73.F1E5.scan55_24a
#check Binary73.F1E5.scan55_24b
#check Binary73.F1E5.group55
#check Binary73.F1E5.scan56_12a
#check Binary73.F1E5.scan56_12b
#check Binary73.F1E5.scan56_13a
#check Binary73.F1E5.scan56_13b
#check Binary73.F1E5.scan56_24a
#check Binary73.F1E5.scan56_24b
#check Binary73.F1E5.group56
#check Binary73.F1E5.scan57_12a
#check Binary73.F1E5.scan57_12b
#check Binary73.F1E5.scan57_13a
#check Binary73.F1E5.scan57_13b
#check Binary73.F1E5.scan57_24a
#check Binary73.F1E5.scan57_24b
#check Binary73.F1E5.group57

#print axioms Binary73.F1E5.scan54_12a
#print axioms Binary73.F1E5.scan54_12b
#print axioms Binary73.F1E5.scan54_13a
#print axioms Binary73.F1E5.scan54_13b
#print axioms Binary73.F1E5.scan54_24a
#print axioms Binary73.F1E5.scan54_24b
#print axioms Binary73.F1E5.group54
#print axioms Binary73.F1E5.scan55_12a
#print axioms Binary73.F1E5.scan55_12b
#print axioms Binary73.F1E5.scan55_13a
#print axioms Binary73.F1E5.scan55_13b
#print axioms Binary73.F1E5.scan55_24a
#print axioms Binary73.F1E5.scan55_24b
#print axioms Binary73.F1E5.group55
#print axioms Binary73.F1E5.scan56_12a
#print axioms Binary73.F1E5.scan56_12b
#print axioms Binary73.F1E5.scan56_13a
#print axioms Binary73.F1E5.scan56_13b
#print axioms Binary73.F1E5.scan56_24a
#print axioms Binary73.F1E5.scan56_24b
#print axioms Binary73.F1E5.group56
#print axioms Binary73.F1E5.scan57_12a
#print axioms Binary73.F1E5.scan57_12b
#print axioms Binary73.F1E5.scan57_13a
#print axioms Binary73.F1E5.scan57_13b
#print axioms Binary73.F1E5.scan57_24a
#print axioms Binary73.F1E5.scan57_24b
#print axioms Binary73.F1E5.group57

end Binary73.F1E5
