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

theorem scan46_12a : groupOK es12a Binary73.F1E7.fs46 = true := by decide +kernel
theorem scan46_12b : groupOK es12b Binary73.F1E7.fs46 = true := by decide +kernel
theorem scan46_13a : groupOK es13a Binary73.F1E7.fs46 = true := by decide +kernel
theorem scan46_13b : groupOK es13b Binary73.F1E7.fs46 = true := by decide +kernel
theorem scan46_24a : groupOK es24a Binary73.F1E7.fs46 = true := by decide +kernel
theorem scan46_24b : groupOK es24b Binary73.F1E7.fs46 = true := by decide +kernel

theorem group46 : groupOK blocks.flatten Binary73.F1E7.fs46 = true :=
  join_blocks Binary73.F1E7.fs46 scan46_12a scan46_12b scan46_13a scan46_13b scan46_24a scan46_24b

theorem scan47_12a : groupOK es12a Binary73.F1E7.fs47 = true := by decide +kernel
theorem scan47_12b : groupOK es12b Binary73.F1E7.fs47 = true := by decide +kernel
theorem scan47_13a : groupOK es13a Binary73.F1E7.fs47 = true := by decide +kernel
theorem scan47_13b : groupOK es13b Binary73.F1E7.fs47 = true := by decide +kernel
theorem scan47_24a : groupOK es24a Binary73.F1E7.fs47 = true := by decide +kernel
theorem scan47_24b : groupOK es24b Binary73.F1E7.fs47 = true := by decide +kernel

theorem group47 : groupOK blocks.flatten Binary73.F1E7.fs47 = true :=
  join_blocks Binary73.F1E7.fs47 scan47_12a scan47_12b scan47_13a scan47_13b scan47_24a scan47_24b

theorem scan48_12a : groupOK es12a Binary73.F1E7.fs48 = true := by decide +kernel
theorem scan48_12b : groupOK es12b Binary73.F1E7.fs48 = true := by decide +kernel
theorem scan48_13a : groupOK es13a Binary73.F1E7.fs48 = true := by decide +kernel
theorem scan48_13b : groupOK es13b Binary73.F1E7.fs48 = true := by decide +kernel
theorem scan48_24a : groupOK es24a Binary73.F1E7.fs48 = true := by decide +kernel
theorem scan48_24b : groupOK es24b Binary73.F1E7.fs48 = true := by decide +kernel

theorem group48 : groupOK blocks.flatten Binary73.F1E7.fs48 = true :=
  join_blocks Binary73.F1E7.fs48 scan48_12a scan48_12b scan48_13a scan48_13b scan48_24a scan48_24b

theorem scan49_12a : groupOK es12a Binary73.F1E7.fs49 = true := by decide +kernel
theorem scan49_12b : groupOK es12b Binary73.F1E7.fs49 = true := by decide +kernel
theorem scan49_13a : groupOK es13a Binary73.F1E7.fs49 = true := by decide +kernel
theorem scan49_13b : groupOK es13b Binary73.F1E7.fs49 = true := by decide +kernel
theorem scan49_24a : groupOK es24a Binary73.F1E7.fs49 = true := by decide +kernel
theorem scan49_24b : groupOK es24b Binary73.F1E7.fs49 = true := by decide +kernel

theorem group49 : groupOK blocks.flatten Binary73.F1E7.fs49 = true :=
  join_blocks Binary73.F1E7.fs49 scan49_12a scan49_12b scan49_13a scan49_13b scan49_24a scan49_24b

#check Binary73.F1E5.scan46_12a
#check Binary73.F1E5.scan46_12b
#check Binary73.F1E5.scan46_13a
#check Binary73.F1E5.scan46_13b
#check Binary73.F1E5.scan46_24a
#check Binary73.F1E5.scan46_24b
#check Binary73.F1E5.group46
#check Binary73.F1E5.scan47_12a
#check Binary73.F1E5.scan47_12b
#check Binary73.F1E5.scan47_13a
#check Binary73.F1E5.scan47_13b
#check Binary73.F1E5.scan47_24a
#check Binary73.F1E5.scan47_24b
#check Binary73.F1E5.group47
#check Binary73.F1E5.scan48_12a
#check Binary73.F1E5.scan48_12b
#check Binary73.F1E5.scan48_13a
#check Binary73.F1E5.scan48_13b
#check Binary73.F1E5.scan48_24a
#check Binary73.F1E5.scan48_24b
#check Binary73.F1E5.group48
#check Binary73.F1E5.scan49_12a
#check Binary73.F1E5.scan49_12b
#check Binary73.F1E5.scan49_13a
#check Binary73.F1E5.scan49_13b
#check Binary73.F1E5.scan49_24a
#check Binary73.F1E5.scan49_24b
#check Binary73.F1E5.group49

#print axioms Binary73.F1E5.scan46_12a
#print axioms Binary73.F1E5.scan46_12b
#print axioms Binary73.F1E5.scan46_13a
#print axioms Binary73.F1E5.scan46_13b
#print axioms Binary73.F1E5.scan46_24a
#print axioms Binary73.F1E5.scan46_24b
#print axioms Binary73.F1E5.group46
#print axioms Binary73.F1E5.scan47_12a
#print axioms Binary73.F1E5.scan47_12b
#print axioms Binary73.F1E5.scan47_13a
#print axioms Binary73.F1E5.scan47_13b
#print axioms Binary73.F1E5.scan47_24a
#print axioms Binary73.F1E5.scan47_24b
#print axioms Binary73.F1E5.group47
#print axioms Binary73.F1E5.scan48_12a
#print axioms Binary73.F1E5.scan48_12b
#print axioms Binary73.F1E5.scan48_13a
#print axioms Binary73.F1E5.scan48_13b
#print axioms Binary73.F1E5.scan48_24a
#print axioms Binary73.F1E5.scan48_24b
#print axioms Binary73.F1E5.group48
#print axioms Binary73.F1E5.scan49_12a
#print axioms Binary73.F1E5.scan49_12b
#print axioms Binary73.F1E5.scan49_13a
#print axioms Binary73.F1E5.scan49_13b
#print axioms Binary73.F1E5.scan49_24a
#print axioms Binary73.F1E5.scan49_24b
#print axioms Binary73.F1E5.group49

end Binary73.F1E5
