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

theorem scan0_12a : groupOK es12a Binary73.F1E7.fs0 = true := by decide +kernel
theorem scan0_12b : groupOK es12b Binary73.F1E7.fs0 = true := by decide +kernel
theorem scan0_13a : groupOK es13a Binary73.F1E7.fs0 = true := by decide +kernel
theorem scan0_13b : groupOK es13b Binary73.F1E7.fs0 = true := by decide +kernel
theorem scan0_24a : groupOK es24a Binary73.F1E7.fs0 = true := by decide +kernel
theorem scan0_24b : groupOK es24b Binary73.F1E7.fs0 = true := by decide +kernel

theorem group0 : groupOK blocks.flatten Binary73.F1E7.fs0 = true :=
  join_blocks Binary73.F1E7.fs0 scan0_12a scan0_12b scan0_13a scan0_13b scan0_24a scan0_24b

#check Binary73.F1E5.scan0_12a
#check Binary73.F1E5.scan0_12b
#check Binary73.F1E5.scan0_13a
#check Binary73.F1E5.scan0_13b
#check Binary73.F1E5.scan0_24a
#check Binary73.F1E5.scan0_24b
#check Binary73.F1E5.group0

#print axioms Binary73.F1E5.scan0_12a
#print axioms Binary73.F1E5.scan0_12b
#print axioms Binary73.F1E5.scan0_13a
#print axioms Binary73.F1E5.scan0_13b
#print axioms Binary73.F1E5.scan0_24a
#print axioms Binary73.F1E5.scan0_24b
#print axioms Binary73.F1E5.group0

end Binary73.F1E5
