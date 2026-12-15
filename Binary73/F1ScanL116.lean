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

theorem scan38_12a : groupOK es12a Binary73.F1E7.fs38 = true := by decide +kernel
theorem scan38_12b : groupOK es12b Binary73.F1E7.fs38 = true := by decide +kernel
theorem scan38_13a : groupOK es13a Binary73.F1E7.fs38 = true := by decide +kernel
theorem scan38_13b : groupOK es13b Binary73.F1E7.fs38 = true := by decide +kernel
theorem scan38_24a : groupOK es24a Binary73.F1E7.fs38 = true := by decide +kernel
theorem scan38_24b : groupOK es24b Binary73.F1E7.fs38 = true := by decide +kernel

theorem group38 : groupOK blocks.flatten Binary73.F1E7.fs38 = true :=
  join_blocks Binary73.F1E7.fs38 scan38_12a scan38_12b scan38_13a scan38_13b scan38_24a scan38_24b

theorem scan39_12a : groupOK es12a Binary73.F1E7.fs39 = true := by decide +kernel
theorem scan39_12b : groupOK es12b Binary73.F1E7.fs39 = true := by decide +kernel
theorem scan39_13a : groupOK es13a Binary73.F1E7.fs39 = true := by decide +kernel
theorem scan39_13b : groupOK es13b Binary73.F1E7.fs39 = true := by decide +kernel
theorem scan39_24a : groupOK es24a Binary73.F1E7.fs39 = true := by decide +kernel
theorem scan39_24b : groupOK es24b Binary73.F1E7.fs39 = true := by decide +kernel

theorem group39 : groupOK blocks.flatten Binary73.F1E7.fs39 = true :=
  join_blocks Binary73.F1E7.fs39 scan39_12a scan39_12b scan39_13a scan39_13b scan39_24a scan39_24b

theorem scan40_12a : groupOK es12a Binary73.F1E7.fs40 = true := by decide +kernel
theorem scan40_12b : groupOK es12b Binary73.F1E7.fs40 = true := by decide +kernel
theorem scan40_13a : groupOK es13a Binary73.F1E7.fs40 = true := by decide +kernel
theorem scan40_13b : groupOK es13b Binary73.F1E7.fs40 = true := by decide +kernel
theorem scan40_24a : groupOK es24a Binary73.F1E7.fs40 = true := by decide +kernel
theorem scan40_24b : groupOK es24b Binary73.F1E7.fs40 = true := by decide +kernel

theorem group40 : groupOK blocks.flatten Binary73.F1E7.fs40 = true :=
  join_blocks Binary73.F1E7.fs40 scan40_12a scan40_12b scan40_13a scan40_13b scan40_24a scan40_24b

theorem scan41_12a : groupOK es12a Binary73.F1E7.fs41 = true := by decide +kernel
theorem scan41_12b : groupOK es12b Binary73.F1E7.fs41 = true := by decide +kernel
theorem scan41_13a : groupOK es13a Binary73.F1E7.fs41 = true := by decide +kernel
theorem scan41_13b : groupOK es13b Binary73.F1E7.fs41 = true := by decide +kernel
theorem scan41_24a : groupOK es24a Binary73.F1E7.fs41 = true := by decide +kernel
theorem scan41_24b : groupOK es24b Binary73.F1E7.fs41 = true := by decide +kernel

theorem group41 : groupOK blocks.flatten Binary73.F1E7.fs41 = true :=
  join_blocks Binary73.F1E7.fs41 scan41_12a scan41_12b scan41_13a scan41_13b scan41_24a scan41_24b

#check Binary73.F1E5.scan38_12a
#check Binary73.F1E5.scan38_12b
#check Binary73.F1E5.scan38_13a
#check Binary73.F1E5.scan38_13b
#check Binary73.F1E5.scan38_24a
#check Binary73.F1E5.scan38_24b
#check Binary73.F1E5.group38
#check Binary73.F1E5.scan39_12a
#check Binary73.F1E5.scan39_12b
#check Binary73.F1E5.scan39_13a
#check Binary73.F1E5.scan39_13b
#check Binary73.F1E5.scan39_24a
#check Binary73.F1E5.scan39_24b
#check Binary73.F1E5.group39
#check Binary73.F1E5.scan40_12a
#check Binary73.F1E5.scan40_12b
#check Binary73.F1E5.scan40_13a
#check Binary73.F1E5.scan40_13b
#check Binary73.F1E5.scan40_24a
#check Binary73.F1E5.scan40_24b
#check Binary73.F1E5.group40
#check Binary73.F1E5.scan41_12a
#check Binary73.F1E5.scan41_12b
#check Binary73.F1E5.scan41_13a
#check Binary73.F1E5.scan41_13b
#check Binary73.F1E5.scan41_24a
#check Binary73.F1E5.scan41_24b
#check Binary73.F1E5.group41

#print axioms Binary73.F1E5.scan38_12a
#print axioms Binary73.F1E5.scan38_12b
#print axioms Binary73.F1E5.scan38_13a
#print axioms Binary73.F1E5.scan38_13b
#print axioms Binary73.F1E5.scan38_24a
#print axioms Binary73.F1E5.scan38_24b
#print axioms Binary73.F1E5.group38
#print axioms Binary73.F1E5.scan39_12a
#print axioms Binary73.F1E5.scan39_12b
#print axioms Binary73.F1E5.scan39_13a
#print axioms Binary73.F1E5.scan39_13b
#print axioms Binary73.F1E5.scan39_24a
#print axioms Binary73.F1E5.scan39_24b
#print axioms Binary73.F1E5.group39
#print axioms Binary73.F1E5.scan40_12a
#print axioms Binary73.F1E5.scan40_12b
#print axioms Binary73.F1E5.scan40_13a
#print axioms Binary73.F1E5.scan40_13b
#print axioms Binary73.F1E5.scan40_24a
#print axioms Binary73.F1E5.scan40_24b
#print axioms Binary73.F1E5.group40
#print axioms Binary73.F1E5.scan41_12a
#print axioms Binary73.F1E5.scan41_12b
#print axioms Binary73.F1E5.scan41_13a
#print axioms Binary73.F1E5.scan41_13b
#print axioms Binary73.F1E5.scan41_24a
#print axioms Binary73.F1E5.scan41_24b
#print axioms Binary73.F1E5.group41

end Binary73.F1E5
