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

theorem scan34_12a : groupOK es12a Binary73.F1E7.fs34 = true := by decide +kernel
theorem scan34_12b : groupOK es12b Binary73.F1E7.fs34 = true := by decide +kernel
theorem scan34_13a : groupOK es13a Binary73.F1E7.fs34 = true := by decide +kernel
theorem scan34_13b : groupOK es13b Binary73.F1E7.fs34 = true := by decide +kernel
theorem scan34_24a : groupOK es24a Binary73.F1E7.fs34 = true := by decide +kernel
theorem scan34_24b : groupOK es24b Binary73.F1E7.fs34 = true := by decide +kernel

theorem group34 : groupOK blocks.flatten Binary73.F1E7.fs34 = true :=
  join_blocks Binary73.F1E7.fs34 scan34_12a scan34_12b scan34_13a scan34_13b scan34_24a scan34_24b

theorem scan35_12a : groupOK es12a Binary73.F1E7.fs35 = true := by decide +kernel
theorem scan35_12b : groupOK es12b Binary73.F1E7.fs35 = true := by decide +kernel
theorem scan35_13a : groupOK es13a Binary73.F1E7.fs35 = true := by decide +kernel
theorem scan35_13b : groupOK es13b Binary73.F1E7.fs35 = true := by decide +kernel
theorem scan35_24a : groupOK es24a Binary73.F1E7.fs35 = true := by decide +kernel
theorem scan35_24b : groupOK es24b Binary73.F1E7.fs35 = true := by decide +kernel

theorem group35 : groupOK blocks.flatten Binary73.F1E7.fs35 = true :=
  join_blocks Binary73.F1E7.fs35 scan35_12a scan35_12b scan35_13a scan35_13b scan35_24a scan35_24b

theorem scan36_12a : groupOK es12a Binary73.F1E7.fs36 = true := by decide +kernel
theorem scan36_12b : groupOK es12b Binary73.F1E7.fs36 = true := by decide +kernel
theorem scan36_13a : groupOK es13a Binary73.F1E7.fs36 = true := by decide +kernel
theorem scan36_13b : groupOK es13b Binary73.F1E7.fs36 = true := by decide +kernel
theorem scan36_24a : groupOK es24a Binary73.F1E7.fs36 = true := by decide +kernel
theorem scan36_24b : groupOK es24b Binary73.F1E7.fs36 = true := by decide +kernel

theorem group36 : groupOK blocks.flatten Binary73.F1E7.fs36 = true :=
  join_blocks Binary73.F1E7.fs36 scan36_12a scan36_12b scan36_13a scan36_13b scan36_24a scan36_24b

theorem scan37_12a : groupOK es12a Binary73.F1E7.fs37 = true := by decide +kernel
theorem scan37_12b : groupOK es12b Binary73.F1E7.fs37 = true := by decide +kernel
theorem scan37_13a : groupOK es13a Binary73.F1E7.fs37 = true := by decide +kernel
theorem scan37_13b : groupOK es13b Binary73.F1E7.fs37 = true := by decide +kernel
theorem scan37_24a : groupOK es24a Binary73.F1E7.fs37 = true := by decide +kernel
theorem scan37_24b : groupOK es24b Binary73.F1E7.fs37 = true := by decide +kernel

theorem group37 : groupOK blocks.flatten Binary73.F1E7.fs37 = true :=
  join_blocks Binary73.F1E7.fs37 scan37_12a scan37_12b scan37_13a scan37_13b scan37_24a scan37_24b

#check Binary73.F1E5.scan34_12a
#check Binary73.F1E5.scan34_12b
#check Binary73.F1E5.scan34_13a
#check Binary73.F1E5.scan34_13b
#check Binary73.F1E5.scan34_24a
#check Binary73.F1E5.scan34_24b
#check Binary73.F1E5.group34
#check Binary73.F1E5.scan35_12a
#check Binary73.F1E5.scan35_12b
#check Binary73.F1E5.scan35_13a
#check Binary73.F1E5.scan35_13b
#check Binary73.F1E5.scan35_24a
#check Binary73.F1E5.scan35_24b
#check Binary73.F1E5.group35
#check Binary73.F1E5.scan36_12a
#check Binary73.F1E5.scan36_12b
#check Binary73.F1E5.scan36_13a
#check Binary73.F1E5.scan36_13b
#check Binary73.F1E5.scan36_24a
#check Binary73.F1E5.scan36_24b
#check Binary73.F1E5.group36
#check Binary73.F1E5.scan37_12a
#check Binary73.F1E5.scan37_12b
#check Binary73.F1E5.scan37_13a
#check Binary73.F1E5.scan37_13b
#check Binary73.F1E5.scan37_24a
#check Binary73.F1E5.scan37_24b
#check Binary73.F1E5.group37

#print axioms Binary73.F1E5.scan34_12a
#print axioms Binary73.F1E5.scan34_12b
#print axioms Binary73.F1E5.scan34_13a
#print axioms Binary73.F1E5.scan34_13b
#print axioms Binary73.F1E5.scan34_24a
#print axioms Binary73.F1E5.scan34_24b
#print axioms Binary73.F1E5.group34
#print axioms Binary73.F1E5.scan35_12a
#print axioms Binary73.F1E5.scan35_12b
#print axioms Binary73.F1E5.scan35_13a
#print axioms Binary73.F1E5.scan35_13b
#print axioms Binary73.F1E5.scan35_24a
#print axioms Binary73.F1E5.scan35_24b
#print axioms Binary73.F1E5.group35
#print axioms Binary73.F1E5.scan36_12a
#print axioms Binary73.F1E5.scan36_12b
#print axioms Binary73.F1E5.scan36_13a
#print axioms Binary73.F1E5.scan36_13b
#print axioms Binary73.F1E5.scan36_24a
#print axioms Binary73.F1E5.scan36_24b
#print axioms Binary73.F1E5.group36
#print axioms Binary73.F1E5.scan37_12a
#print axioms Binary73.F1E5.scan37_12b
#print axioms Binary73.F1E5.scan37_13a
#print axioms Binary73.F1E5.scan37_13b
#print axioms Binary73.F1E5.scan37_24a
#print axioms Binary73.F1E5.scan37_24b
#print axioms Binary73.F1E5.group37

end Binary73.F1E5
