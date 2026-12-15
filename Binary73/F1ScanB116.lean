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

theorem scan32_12a : groupOK es12a Binary73.F1E7.fs32 = true := by decide +kernel
theorem scan32_12b : groupOK es12b Binary73.F1E7.fs32 = true := by decide +kernel
theorem scan32_13a : groupOK es13a Binary73.F1E7.fs32 = true := by decide +kernel
theorem scan32_13b : groupOK es13b Binary73.F1E7.fs32 = true := by decide +kernel
theorem scan32_24a : groupOK es24a Binary73.F1E7.fs32 = true := by decide +kernel
theorem scan32_24b : groupOK es24b Binary73.F1E7.fs32 = true := by decide +kernel

theorem group32 : groupOK blocks.flatten Binary73.F1E7.fs32 = true :=
  join_blocks Binary73.F1E7.fs32 scan32_12a scan32_12b scan32_13a scan32_13b scan32_24a scan32_24b

#check Binary73.F1E5.scan32_12a
#check Binary73.F1E5.scan32_12b
#check Binary73.F1E5.scan32_13a
#check Binary73.F1E5.scan32_13b
#check Binary73.F1E5.scan32_24a
#check Binary73.F1E5.scan32_24b
#check Binary73.F1E5.group32

#print axioms Binary73.F1E5.scan32_12a
#print axioms Binary73.F1E5.scan32_12b
#print axioms Binary73.F1E5.scan32_13a
#print axioms Binary73.F1E5.scan32_13b
#print axioms Binary73.F1E5.scan32_24a
#print axioms Binary73.F1E5.scan32_24b
#print axioms Binary73.F1E5.group32

end Binary73.F1E5
