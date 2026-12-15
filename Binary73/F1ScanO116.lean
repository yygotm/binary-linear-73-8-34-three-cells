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

theorem scan50_12a : groupOK es12a Binary73.F1E7.fs50 = true := by decide +kernel
theorem scan50_12b : groupOK es12b Binary73.F1E7.fs50 = true := by decide +kernel
theorem scan50_13a : groupOK es13a Binary73.F1E7.fs50 = true := by decide +kernel
theorem scan50_13b : groupOK es13b Binary73.F1E7.fs50 = true := by decide +kernel
theorem scan50_24a : groupOK es24a Binary73.F1E7.fs50 = true := by decide +kernel
theorem scan50_24b : groupOK es24b Binary73.F1E7.fs50 = true := by decide +kernel

theorem group50 : groupOK blocks.flatten Binary73.F1E7.fs50 = true :=
  join_blocks Binary73.F1E7.fs50 scan50_12a scan50_12b scan50_13a scan50_13b scan50_24a scan50_24b

theorem scan51_12a : groupOK es12a Binary73.F1E7.fs51 = true := by decide +kernel
theorem scan51_12b : groupOK es12b Binary73.F1E7.fs51 = true := by decide +kernel
theorem scan51_13a : groupOK es13a Binary73.F1E7.fs51 = true := by decide +kernel
theorem scan51_13b : groupOK es13b Binary73.F1E7.fs51 = true := by decide +kernel
theorem scan51_24a : groupOK es24a Binary73.F1E7.fs51 = true := by decide +kernel
theorem scan51_24b : groupOK es24b Binary73.F1E7.fs51 = true := by decide +kernel

theorem group51 : groupOK blocks.flatten Binary73.F1E7.fs51 = true :=
  join_blocks Binary73.F1E7.fs51 scan51_12a scan51_12b scan51_13a scan51_13b scan51_24a scan51_24b

theorem scan52_12a : groupOK es12a Binary73.F1E7.fs52 = true := by decide +kernel
theorem scan52_12b : groupOK es12b Binary73.F1E7.fs52 = true := by decide +kernel
theorem scan52_13a : groupOK es13a Binary73.F1E7.fs52 = true := by decide +kernel
theorem scan52_13b : groupOK es13b Binary73.F1E7.fs52 = true := by decide +kernel
theorem scan52_24a : groupOK es24a Binary73.F1E7.fs52 = true := by decide +kernel
theorem scan52_24b : groupOK es24b Binary73.F1E7.fs52 = true := by decide +kernel

theorem group52 : groupOK blocks.flatten Binary73.F1E7.fs52 = true :=
  join_blocks Binary73.F1E7.fs52 scan52_12a scan52_12b scan52_13a scan52_13b scan52_24a scan52_24b

theorem scan53_12a : groupOK es12a Binary73.F1E7.fs53 = true := by decide +kernel
theorem scan53_12b : groupOK es12b Binary73.F1E7.fs53 = true := by decide +kernel
theorem scan53_13a : groupOK es13a Binary73.F1E7.fs53 = true := by decide +kernel
theorem scan53_13b : groupOK es13b Binary73.F1E7.fs53 = true := by decide +kernel
theorem scan53_24a : groupOK es24a Binary73.F1E7.fs53 = true := by decide +kernel
theorem scan53_24b : groupOK es24b Binary73.F1E7.fs53 = true := by decide +kernel

theorem group53 : groupOK blocks.flatten Binary73.F1E7.fs53 = true :=
  join_blocks Binary73.F1E7.fs53 scan53_12a scan53_12b scan53_13a scan53_13b scan53_24a scan53_24b

#check Binary73.F1E5.scan50_12a
#check Binary73.F1E5.scan50_12b
#check Binary73.F1E5.scan50_13a
#check Binary73.F1E5.scan50_13b
#check Binary73.F1E5.scan50_24a
#check Binary73.F1E5.scan50_24b
#check Binary73.F1E5.group50
#check Binary73.F1E5.scan51_12a
#check Binary73.F1E5.scan51_12b
#check Binary73.F1E5.scan51_13a
#check Binary73.F1E5.scan51_13b
#check Binary73.F1E5.scan51_24a
#check Binary73.F1E5.scan51_24b
#check Binary73.F1E5.group51
#check Binary73.F1E5.scan52_12a
#check Binary73.F1E5.scan52_12b
#check Binary73.F1E5.scan52_13a
#check Binary73.F1E5.scan52_13b
#check Binary73.F1E5.scan52_24a
#check Binary73.F1E5.scan52_24b
#check Binary73.F1E5.group52
#check Binary73.F1E5.scan53_12a
#check Binary73.F1E5.scan53_12b
#check Binary73.F1E5.scan53_13a
#check Binary73.F1E5.scan53_13b
#check Binary73.F1E5.scan53_24a
#check Binary73.F1E5.scan53_24b
#check Binary73.F1E5.group53

#print axioms Binary73.F1E5.scan50_12a
#print axioms Binary73.F1E5.scan50_12b
#print axioms Binary73.F1E5.scan50_13a
#print axioms Binary73.F1E5.scan50_13b
#print axioms Binary73.F1E5.scan50_24a
#print axioms Binary73.F1E5.scan50_24b
#print axioms Binary73.F1E5.group50
#print axioms Binary73.F1E5.scan51_12a
#print axioms Binary73.F1E5.scan51_12b
#print axioms Binary73.F1E5.scan51_13a
#print axioms Binary73.F1E5.scan51_13b
#print axioms Binary73.F1E5.scan51_24a
#print axioms Binary73.F1E5.scan51_24b
#print axioms Binary73.F1E5.group51
#print axioms Binary73.F1E5.scan52_12a
#print axioms Binary73.F1E5.scan52_12b
#print axioms Binary73.F1E5.scan52_13a
#print axioms Binary73.F1E5.scan52_13b
#print axioms Binary73.F1E5.scan52_24a
#print axioms Binary73.F1E5.scan52_24b
#print axioms Binary73.F1E5.group52
#print axioms Binary73.F1E5.scan53_12a
#print axioms Binary73.F1E5.scan53_12b
#print axioms Binary73.F1E5.scan53_13a
#print axioms Binary73.F1E5.scan53_13b
#print axioms Binary73.F1E5.scan53_24a
#print axioms Binary73.F1E5.scan53_24b
#print axioms Binary73.F1E5.group53

end Binary73.F1E5
