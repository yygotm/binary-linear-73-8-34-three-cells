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

theorem scan17_12a : groupOK es12a Binary73.F1E7.fs17 = true := by decide +kernel
theorem scan17_12b : groupOK es12b Binary73.F1E7.fs17 = true := by decide +kernel
theorem scan17_13a : groupOK es13a Binary73.F1E7.fs17 = true := by decide +kernel
theorem scan17_13b : groupOK es13b Binary73.F1E7.fs17 = true := by decide +kernel
theorem scan17_24a : groupOK es24a Binary73.F1E7.fs17 = true := by decide +kernel
theorem scan17_24b : groupOK es24b Binary73.F1E7.fs17 = true := by decide +kernel

theorem group17 : groupOK blocks.flatten Binary73.F1E7.fs17 = true :=
  join_blocks Binary73.F1E7.fs17 scan17_12a scan17_12b scan17_13a scan17_13b scan17_24a scan17_24b

theorem scan18_12a : groupOK es12a Binary73.F1E7.fs18 = true := by decide +kernel
theorem scan18_12b : groupOK es12b Binary73.F1E7.fs18 = true := by decide +kernel
theorem scan18_13a : groupOK es13a Binary73.F1E7.fs18 = true := by decide +kernel
theorem scan18_13b : groupOK es13b Binary73.F1E7.fs18 = true := by decide +kernel
theorem scan18_24a : groupOK es24a Binary73.F1E7.fs18 = true := by decide +kernel
theorem scan18_24b : groupOK es24b Binary73.F1E7.fs18 = true := by decide +kernel

theorem group18 : groupOK blocks.flatten Binary73.F1E7.fs18 = true :=
  join_blocks Binary73.F1E7.fs18 scan18_12a scan18_12b scan18_13a scan18_13b scan18_24a scan18_24b

theorem scan19_12a : groupOK es12a Binary73.F1E7.fs19 = true := by decide +kernel
theorem scan19_12b : groupOK es12b Binary73.F1E7.fs19 = true := by decide +kernel
theorem scan19_13a : groupOK es13a Binary73.F1E7.fs19 = true := by decide +kernel
theorem scan19_13b : groupOK es13b Binary73.F1E7.fs19 = true := by decide +kernel
theorem scan19_24a : groupOK es24a Binary73.F1E7.fs19 = true := by decide +kernel
theorem scan19_24b : groupOK es24b Binary73.F1E7.fs19 = true := by decide +kernel

theorem group19 : groupOK blocks.flatten Binary73.F1E7.fs19 = true :=
  join_blocks Binary73.F1E7.fs19 scan19_12a scan19_12b scan19_13a scan19_13b scan19_24a scan19_24b

theorem scan20_12a : groupOK es12a Binary73.F1E7.fs20 = true := by decide +kernel
theorem scan20_12b : groupOK es12b Binary73.F1E7.fs20 = true := by decide +kernel
theorem scan20_13a : groupOK es13a Binary73.F1E7.fs20 = true := by decide +kernel
theorem scan20_13b : groupOK es13b Binary73.F1E7.fs20 = true := by decide +kernel
theorem scan20_24a : groupOK es24a Binary73.F1E7.fs20 = true := by decide +kernel
theorem scan20_24b : groupOK es24b Binary73.F1E7.fs20 = true := by decide +kernel

theorem group20 : groupOK blocks.flatten Binary73.F1E7.fs20 = true :=
  join_blocks Binary73.F1E7.fs20 scan20_12a scan20_12b scan20_13a scan20_13b scan20_24a scan20_24b

#check Binary73.F1E5.scan17_12a
#check Binary73.F1E5.scan17_12b
#check Binary73.F1E5.scan17_13a
#check Binary73.F1E5.scan17_13b
#check Binary73.F1E5.scan17_24a
#check Binary73.F1E5.scan17_24b
#check Binary73.F1E5.group17
#check Binary73.F1E5.scan18_12a
#check Binary73.F1E5.scan18_12b
#check Binary73.F1E5.scan18_13a
#check Binary73.F1E5.scan18_13b
#check Binary73.F1E5.scan18_24a
#check Binary73.F1E5.scan18_24b
#check Binary73.F1E5.group18
#check Binary73.F1E5.scan19_12a
#check Binary73.F1E5.scan19_12b
#check Binary73.F1E5.scan19_13a
#check Binary73.F1E5.scan19_13b
#check Binary73.F1E5.scan19_24a
#check Binary73.F1E5.scan19_24b
#check Binary73.F1E5.group19
#check Binary73.F1E5.scan20_12a
#check Binary73.F1E5.scan20_12b
#check Binary73.F1E5.scan20_13a
#check Binary73.F1E5.scan20_13b
#check Binary73.F1E5.scan20_24a
#check Binary73.F1E5.scan20_24b
#check Binary73.F1E5.group20

#print axioms Binary73.F1E5.scan17_12a
#print axioms Binary73.F1E5.scan17_12b
#print axioms Binary73.F1E5.scan17_13a
#print axioms Binary73.F1E5.scan17_13b
#print axioms Binary73.F1E5.scan17_24a
#print axioms Binary73.F1E5.scan17_24b
#print axioms Binary73.F1E5.group17
#print axioms Binary73.F1E5.scan18_12a
#print axioms Binary73.F1E5.scan18_12b
#print axioms Binary73.F1E5.scan18_13a
#print axioms Binary73.F1E5.scan18_13b
#print axioms Binary73.F1E5.scan18_24a
#print axioms Binary73.F1E5.scan18_24b
#print axioms Binary73.F1E5.group18
#print axioms Binary73.F1E5.scan19_12a
#print axioms Binary73.F1E5.scan19_12b
#print axioms Binary73.F1E5.scan19_13a
#print axioms Binary73.F1E5.scan19_13b
#print axioms Binary73.F1E5.scan19_24a
#print axioms Binary73.F1E5.scan19_24b
#print axioms Binary73.F1E5.group19
#print axioms Binary73.F1E5.scan20_12a
#print axioms Binary73.F1E5.scan20_12b
#print axioms Binary73.F1E5.scan20_13a
#print axioms Binary73.F1E5.scan20_13b
#print axioms Binary73.F1E5.scan20_24a
#print axioms Binary73.F1E5.scan20_24b
#print axioms Binary73.F1E5.group20

end Binary73.F1E5
