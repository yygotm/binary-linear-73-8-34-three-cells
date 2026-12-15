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

theorem scan58_12a : groupOK es12a Binary73.F1E7.fs58 = true := by decide +kernel
theorem scan58_12b : groupOK es12b Binary73.F1E7.fs58 = true := by decide +kernel
theorem scan58_13a : groupOK es13a Binary73.F1E7.fs58 = true := by decide +kernel
theorem scan58_13b : groupOK es13b Binary73.F1E7.fs58 = true := by decide +kernel
theorem scan58_24a : groupOK es24a Binary73.F1E7.fs58 = true := by decide +kernel
theorem scan58_24b : groupOK es24b Binary73.F1E7.fs58 = true := by decide +kernel

theorem group58 : groupOK blocks.flatten Binary73.F1E7.fs58 = true :=
  join_blocks Binary73.F1E7.fs58 scan58_12a scan58_12b scan58_13a scan58_13b scan58_24a scan58_24b

theorem scan59_12a : groupOK es12a Binary73.F1E7.fs59 = true := by decide +kernel
theorem scan59_12b : groupOK es12b Binary73.F1E7.fs59 = true := by decide +kernel
theorem scan59_13a : groupOK es13a Binary73.F1E7.fs59 = true := by decide +kernel
theorem scan59_13b : groupOK es13b Binary73.F1E7.fs59 = true := by decide +kernel
theorem scan59_24a : groupOK es24a Binary73.F1E7.fs59 = true := by decide +kernel
theorem scan59_24b : groupOK es24b Binary73.F1E7.fs59 = true := by decide +kernel

theorem group59 : groupOK blocks.flatten Binary73.F1E7.fs59 = true :=
  join_blocks Binary73.F1E7.fs59 scan59_12a scan59_12b scan59_13a scan59_13b scan59_24a scan59_24b

#check Binary73.F1E5.scan58_12a
#check Binary73.F1E5.scan58_12b
#check Binary73.F1E5.scan58_13a
#check Binary73.F1E5.scan58_13b
#check Binary73.F1E5.scan58_24a
#check Binary73.F1E5.scan58_24b
#check Binary73.F1E5.group58
#check Binary73.F1E5.scan59_12a
#check Binary73.F1E5.scan59_12b
#check Binary73.F1E5.scan59_13a
#check Binary73.F1E5.scan59_13b
#check Binary73.F1E5.scan59_24a
#check Binary73.F1E5.scan59_24b
#check Binary73.F1E5.group59

#print axioms Binary73.F1E5.scan58_12a
#print axioms Binary73.F1E5.scan58_12b
#print axioms Binary73.F1E5.scan58_13a
#print axioms Binary73.F1E5.scan58_13b
#print axioms Binary73.F1E5.scan58_24a
#print axioms Binary73.F1E5.scan58_24b
#print axioms Binary73.F1E5.group58
#print axioms Binary73.F1E5.scan59_12a
#print axioms Binary73.F1E5.scan59_12b
#print axioms Binary73.F1E5.scan59_13a
#print axioms Binary73.F1E5.scan59_13b
#print axioms Binary73.F1E5.scan59_24a
#print axioms Binary73.F1E5.scan59_24b
#print axioms Binary73.F1E5.group59

end Binary73.F1E5
