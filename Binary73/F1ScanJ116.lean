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

theorem scan29_12a : groupOK es12a Binary73.F1E7.fs29 = true := by decide +kernel
theorem scan29_12b : groupOK es12b Binary73.F1E7.fs29 = true := by decide +kernel
theorem scan29_13a : groupOK es13a Binary73.F1E7.fs29 = true := by decide +kernel
theorem scan29_13b : groupOK es13b Binary73.F1E7.fs29 = true := by decide +kernel
theorem scan29_24a : groupOK es24a Binary73.F1E7.fs29 = true := by decide +kernel
theorem scan29_24b : groupOK es24b Binary73.F1E7.fs29 = true := by decide +kernel

theorem group29 : groupOK blocks.flatten Binary73.F1E7.fs29 = true :=
  join_blocks Binary73.F1E7.fs29 scan29_12a scan29_12b scan29_13a scan29_13b scan29_24a scan29_24b

theorem scan30_12a : groupOK es12a Binary73.F1E7.fs30 = true := by decide +kernel
theorem scan30_12b : groupOK es12b Binary73.F1E7.fs30 = true := by decide +kernel
theorem scan30_13a : groupOK es13a Binary73.F1E7.fs30 = true := by decide +kernel
theorem scan30_13b : groupOK es13b Binary73.F1E7.fs30 = true := by decide +kernel
theorem scan30_24a : groupOK es24a Binary73.F1E7.fs30 = true := by decide +kernel
theorem scan30_24b : groupOK es24b Binary73.F1E7.fs30 = true := by decide +kernel

theorem group30 : groupOK blocks.flatten Binary73.F1E7.fs30 = true :=
  join_blocks Binary73.F1E7.fs30 scan30_12a scan30_12b scan30_13a scan30_13b scan30_24a scan30_24b

theorem scan31_12a : groupOK es12a Binary73.F1E7.fs31 = true := by decide +kernel
theorem scan31_12b : groupOK es12b Binary73.F1E7.fs31 = true := by decide +kernel
theorem scan31_13a : groupOK es13a Binary73.F1E7.fs31 = true := by decide +kernel
theorem scan31_13b : groupOK es13b Binary73.F1E7.fs31 = true := by decide +kernel
theorem scan31_24a : groupOK es24a Binary73.F1E7.fs31 = true := by decide +kernel
theorem scan31_24b : groupOK es24b Binary73.F1E7.fs31 = true := by decide +kernel

theorem group31 : groupOK blocks.flatten Binary73.F1E7.fs31 = true :=
  join_blocks Binary73.F1E7.fs31 scan31_12a scan31_12b scan31_13a scan31_13b scan31_24a scan31_24b

theorem scan33_12a : groupOK es12a Binary73.F1E7.fs33 = true := by decide +kernel
theorem scan33_12b : groupOK es12b Binary73.F1E7.fs33 = true := by decide +kernel
theorem scan33_13a : groupOK es13a Binary73.F1E7.fs33 = true := by decide +kernel
theorem scan33_13b : groupOK es13b Binary73.F1E7.fs33 = true := by decide +kernel
theorem scan33_24a : groupOK es24a Binary73.F1E7.fs33 = true := by decide +kernel
theorem scan33_24b : groupOK es24b Binary73.F1E7.fs33 = true := by decide +kernel

theorem group33 : groupOK blocks.flatten Binary73.F1E7.fs33 = true :=
  join_blocks Binary73.F1E7.fs33 scan33_12a scan33_12b scan33_13a scan33_13b scan33_24a scan33_24b

#check Binary73.F1E5.scan29_12a
#check Binary73.F1E5.scan29_12b
#check Binary73.F1E5.scan29_13a
#check Binary73.F1E5.scan29_13b
#check Binary73.F1E5.scan29_24a
#check Binary73.F1E5.scan29_24b
#check Binary73.F1E5.group29
#check Binary73.F1E5.scan30_12a
#check Binary73.F1E5.scan30_12b
#check Binary73.F1E5.scan30_13a
#check Binary73.F1E5.scan30_13b
#check Binary73.F1E5.scan30_24a
#check Binary73.F1E5.scan30_24b
#check Binary73.F1E5.group30
#check Binary73.F1E5.scan31_12a
#check Binary73.F1E5.scan31_12b
#check Binary73.F1E5.scan31_13a
#check Binary73.F1E5.scan31_13b
#check Binary73.F1E5.scan31_24a
#check Binary73.F1E5.scan31_24b
#check Binary73.F1E5.group31
#check Binary73.F1E5.scan33_12a
#check Binary73.F1E5.scan33_12b
#check Binary73.F1E5.scan33_13a
#check Binary73.F1E5.scan33_13b
#check Binary73.F1E5.scan33_24a
#check Binary73.F1E5.scan33_24b
#check Binary73.F1E5.group33

#print axioms Binary73.F1E5.scan29_12a
#print axioms Binary73.F1E5.scan29_12b
#print axioms Binary73.F1E5.scan29_13a
#print axioms Binary73.F1E5.scan29_13b
#print axioms Binary73.F1E5.scan29_24a
#print axioms Binary73.F1E5.scan29_24b
#print axioms Binary73.F1E5.group29
#print axioms Binary73.F1E5.scan30_12a
#print axioms Binary73.F1E5.scan30_12b
#print axioms Binary73.F1E5.scan30_13a
#print axioms Binary73.F1E5.scan30_13b
#print axioms Binary73.F1E5.scan30_24a
#print axioms Binary73.F1E5.scan30_24b
#print axioms Binary73.F1E5.group30
#print axioms Binary73.F1E5.scan31_12a
#print axioms Binary73.F1E5.scan31_12b
#print axioms Binary73.F1E5.scan31_13a
#print axioms Binary73.F1E5.scan31_13b
#print axioms Binary73.F1E5.scan31_24a
#print axioms Binary73.F1E5.scan31_24b
#print axioms Binary73.F1E5.group31
#print axioms Binary73.F1E5.scan33_12a
#print axioms Binary73.F1E5.scan33_12b
#print axioms Binary73.F1E5.scan33_13a
#print axioms Binary73.F1E5.scan33_13b
#print axioms Binary73.F1E5.scan33_24a
#print axioms Binary73.F1E5.scan33_24b
#print axioms Binary73.F1E5.group33

end Binary73.F1E5
