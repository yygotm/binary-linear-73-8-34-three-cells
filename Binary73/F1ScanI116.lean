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

theorem scan25_12a : groupOK es12a Binary73.F1E7.fs25 = true := by decide +kernel
theorem scan25_12b : groupOK es12b Binary73.F1E7.fs25 = true := by decide +kernel
theorem scan25_13a : groupOK es13a Binary73.F1E7.fs25 = true := by decide +kernel
theorem scan25_13b : groupOK es13b Binary73.F1E7.fs25 = true := by decide +kernel
theorem scan25_24a : groupOK es24a Binary73.F1E7.fs25 = true := by decide +kernel
theorem scan25_24b : groupOK es24b Binary73.F1E7.fs25 = true := by decide +kernel

theorem group25 : groupOK blocks.flatten Binary73.F1E7.fs25 = true :=
  join_blocks Binary73.F1E7.fs25 scan25_12a scan25_12b scan25_13a scan25_13b scan25_24a scan25_24b

theorem scan26_12a : groupOK es12a Binary73.F1E7.fs26 = true := by decide +kernel
theorem scan26_12b : groupOK es12b Binary73.F1E7.fs26 = true := by decide +kernel
theorem scan26_13a : groupOK es13a Binary73.F1E7.fs26 = true := by decide +kernel
theorem scan26_13b : groupOK es13b Binary73.F1E7.fs26 = true := by decide +kernel
theorem scan26_24a : groupOK es24a Binary73.F1E7.fs26 = true := by decide +kernel
theorem scan26_24b : groupOK es24b Binary73.F1E7.fs26 = true := by decide +kernel

theorem group26 : groupOK blocks.flatten Binary73.F1E7.fs26 = true :=
  join_blocks Binary73.F1E7.fs26 scan26_12a scan26_12b scan26_13a scan26_13b scan26_24a scan26_24b

theorem scan27_12a : groupOK es12a Binary73.F1E7.fs27 = true := by decide +kernel
theorem scan27_12b : groupOK es12b Binary73.F1E7.fs27 = true := by decide +kernel
theorem scan27_13a : groupOK es13a Binary73.F1E7.fs27 = true := by decide +kernel
theorem scan27_13b : groupOK es13b Binary73.F1E7.fs27 = true := by decide +kernel
theorem scan27_24a : groupOK es24a Binary73.F1E7.fs27 = true := by decide +kernel
theorem scan27_24b : groupOK es24b Binary73.F1E7.fs27 = true := by decide +kernel

theorem group27 : groupOK blocks.flatten Binary73.F1E7.fs27 = true :=
  join_blocks Binary73.F1E7.fs27 scan27_12a scan27_12b scan27_13a scan27_13b scan27_24a scan27_24b

theorem scan28_12a : groupOK es12a Binary73.F1E7.fs28 = true := by decide +kernel
theorem scan28_12b : groupOK es12b Binary73.F1E7.fs28 = true := by decide +kernel
theorem scan28_13a : groupOK es13a Binary73.F1E7.fs28 = true := by decide +kernel
theorem scan28_13b : groupOK es13b Binary73.F1E7.fs28 = true := by decide +kernel
theorem scan28_24a : groupOK es24a Binary73.F1E7.fs28 = true := by decide +kernel
theorem scan28_24b : groupOK es24b Binary73.F1E7.fs28 = true := by decide +kernel

theorem group28 : groupOK blocks.flatten Binary73.F1E7.fs28 = true :=
  join_blocks Binary73.F1E7.fs28 scan28_12a scan28_12b scan28_13a scan28_13b scan28_24a scan28_24b

#check Binary73.F1E5.scan25_12a
#check Binary73.F1E5.scan25_12b
#check Binary73.F1E5.scan25_13a
#check Binary73.F1E5.scan25_13b
#check Binary73.F1E5.scan25_24a
#check Binary73.F1E5.scan25_24b
#check Binary73.F1E5.group25
#check Binary73.F1E5.scan26_12a
#check Binary73.F1E5.scan26_12b
#check Binary73.F1E5.scan26_13a
#check Binary73.F1E5.scan26_13b
#check Binary73.F1E5.scan26_24a
#check Binary73.F1E5.scan26_24b
#check Binary73.F1E5.group26
#check Binary73.F1E5.scan27_12a
#check Binary73.F1E5.scan27_12b
#check Binary73.F1E5.scan27_13a
#check Binary73.F1E5.scan27_13b
#check Binary73.F1E5.scan27_24a
#check Binary73.F1E5.scan27_24b
#check Binary73.F1E5.group27
#check Binary73.F1E5.scan28_12a
#check Binary73.F1E5.scan28_12b
#check Binary73.F1E5.scan28_13a
#check Binary73.F1E5.scan28_13b
#check Binary73.F1E5.scan28_24a
#check Binary73.F1E5.scan28_24b
#check Binary73.F1E5.group28

#print axioms Binary73.F1E5.scan25_12a
#print axioms Binary73.F1E5.scan25_12b
#print axioms Binary73.F1E5.scan25_13a
#print axioms Binary73.F1E5.scan25_13b
#print axioms Binary73.F1E5.scan25_24a
#print axioms Binary73.F1E5.scan25_24b
#print axioms Binary73.F1E5.group25
#print axioms Binary73.F1E5.scan26_12a
#print axioms Binary73.F1E5.scan26_12b
#print axioms Binary73.F1E5.scan26_13a
#print axioms Binary73.F1E5.scan26_13b
#print axioms Binary73.F1E5.scan26_24a
#print axioms Binary73.F1E5.scan26_24b
#print axioms Binary73.F1E5.group26
#print axioms Binary73.F1E5.scan27_12a
#print axioms Binary73.F1E5.scan27_12b
#print axioms Binary73.F1E5.scan27_13a
#print axioms Binary73.F1E5.scan27_13b
#print axioms Binary73.F1E5.scan27_24a
#print axioms Binary73.F1E5.scan27_24b
#print axioms Binary73.F1E5.group27
#print axioms Binary73.F1E5.scan28_12a
#print axioms Binary73.F1E5.scan28_12b
#print axioms Binary73.F1E5.scan28_13a
#print axioms Binary73.F1E5.scan28_13b
#print axioms Binary73.F1E5.scan28_24a
#print axioms Binary73.F1E5.scan28_24b
#print axioms Binary73.F1E5.group28

end Binary73.F1E5
