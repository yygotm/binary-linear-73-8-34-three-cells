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

theorem scan9_12a : groupOK es12a Binary73.F1E7.fs9 = true := by decide +kernel
theorem scan9_12b : groupOK es12b Binary73.F1E7.fs9 = true := by decide +kernel
theorem scan9_13a : groupOK es13a Binary73.F1E7.fs9 = true := by decide +kernel
theorem scan9_13b : groupOK es13b Binary73.F1E7.fs9 = true := by decide +kernel
theorem scan9_24a : groupOK es24a Binary73.F1E7.fs9 = true := by decide +kernel
theorem scan9_24b : groupOK es24b Binary73.F1E7.fs9 = true := by decide +kernel

theorem group9 : groupOK blocks.flatten Binary73.F1E7.fs9 = true :=
  join_blocks Binary73.F1E7.fs9 scan9_12a scan9_12b scan9_13a scan9_13b scan9_24a scan9_24b

theorem scan10_12a : groupOK es12a Binary73.F1E7.fs10 = true := by decide +kernel
theorem scan10_12b : groupOK es12b Binary73.F1E7.fs10 = true := by decide +kernel
theorem scan10_13a : groupOK es13a Binary73.F1E7.fs10 = true := by decide +kernel
theorem scan10_13b : groupOK es13b Binary73.F1E7.fs10 = true := by decide +kernel
theorem scan10_24a : groupOK es24a Binary73.F1E7.fs10 = true := by decide +kernel
theorem scan10_24b : groupOK es24b Binary73.F1E7.fs10 = true := by decide +kernel

theorem group10 : groupOK blocks.flatten Binary73.F1E7.fs10 = true :=
  join_blocks Binary73.F1E7.fs10 scan10_12a scan10_12b scan10_13a scan10_13b scan10_24a scan10_24b

theorem scan11_12a : groupOK es12a Binary73.F1E7.fs11 = true := by decide +kernel
theorem scan11_12b : groupOK es12b Binary73.F1E7.fs11 = true := by decide +kernel
theorem scan11_13a : groupOK es13a Binary73.F1E7.fs11 = true := by decide +kernel
theorem scan11_13b : groupOK es13b Binary73.F1E7.fs11 = true := by decide +kernel
theorem scan11_24a : groupOK es24a Binary73.F1E7.fs11 = true := by decide +kernel
theorem scan11_24b : groupOK es24b Binary73.F1E7.fs11 = true := by decide +kernel

theorem group11 : groupOK blocks.flatten Binary73.F1E7.fs11 = true :=
  join_blocks Binary73.F1E7.fs11 scan11_12a scan11_12b scan11_13a scan11_13b scan11_24a scan11_24b

theorem scan12_12a : groupOK es12a Binary73.F1E7.fs12 = true := by decide +kernel
theorem scan12_12b : groupOK es12b Binary73.F1E7.fs12 = true := by decide +kernel
theorem scan12_13a : groupOK es13a Binary73.F1E7.fs12 = true := by decide +kernel
theorem scan12_13b : groupOK es13b Binary73.F1E7.fs12 = true := by decide +kernel
theorem scan12_24a : groupOK es24a Binary73.F1E7.fs12 = true := by decide +kernel
theorem scan12_24b : groupOK es24b Binary73.F1E7.fs12 = true := by decide +kernel

theorem group12 : groupOK blocks.flatten Binary73.F1E7.fs12 = true :=
  join_blocks Binary73.F1E7.fs12 scan12_12a scan12_12b scan12_13a scan12_13b scan12_24a scan12_24b

#check Binary73.F1E5.scan9_12a
#check Binary73.F1E5.scan9_12b
#check Binary73.F1E5.scan9_13a
#check Binary73.F1E5.scan9_13b
#check Binary73.F1E5.scan9_24a
#check Binary73.F1E5.scan9_24b
#check Binary73.F1E5.group9
#check Binary73.F1E5.scan10_12a
#check Binary73.F1E5.scan10_12b
#check Binary73.F1E5.scan10_13a
#check Binary73.F1E5.scan10_13b
#check Binary73.F1E5.scan10_24a
#check Binary73.F1E5.scan10_24b
#check Binary73.F1E5.group10
#check Binary73.F1E5.scan11_12a
#check Binary73.F1E5.scan11_12b
#check Binary73.F1E5.scan11_13a
#check Binary73.F1E5.scan11_13b
#check Binary73.F1E5.scan11_24a
#check Binary73.F1E5.scan11_24b
#check Binary73.F1E5.group11
#check Binary73.F1E5.scan12_12a
#check Binary73.F1E5.scan12_12b
#check Binary73.F1E5.scan12_13a
#check Binary73.F1E5.scan12_13b
#check Binary73.F1E5.scan12_24a
#check Binary73.F1E5.scan12_24b
#check Binary73.F1E5.group12

#print axioms Binary73.F1E5.scan9_12a
#print axioms Binary73.F1E5.scan9_12b
#print axioms Binary73.F1E5.scan9_13a
#print axioms Binary73.F1E5.scan9_13b
#print axioms Binary73.F1E5.scan9_24a
#print axioms Binary73.F1E5.scan9_24b
#print axioms Binary73.F1E5.group9
#print axioms Binary73.F1E5.scan10_12a
#print axioms Binary73.F1E5.scan10_12b
#print axioms Binary73.F1E5.scan10_13a
#print axioms Binary73.F1E5.scan10_13b
#print axioms Binary73.F1E5.scan10_24a
#print axioms Binary73.F1E5.scan10_24b
#print axioms Binary73.F1E5.group10
#print axioms Binary73.F1E5.scan11_12a
#print axioms Binary73.F1E5.scan11_12b
#print axioms Binary73.F1E5.scan11_13a
#print axioms Binary73.F1E5.scan11_13b
#print axioms Binary73.F1E5.scan11_24a
#print axioms Binary73.F1E5.scan11_24b
#print axioms Binary73.F1E5.group11
#print axioms Binary73.F1E5.scan12_12a
#print axioms Binary73.F1E5.scan12_12b
#print axioms Binary73.F1E5.scan12_13a
#print axioms Binary73.F1E5.scan12_13b
#print axioms Binary73.F1E5.scan12_24a
#print axioms Binary73.F1E5.scan12_24b
#print axioms Binary73.F1E5.group12

end Binary73.F1E5
