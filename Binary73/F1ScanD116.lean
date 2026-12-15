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

theorem scan5_12a : groupOK es12a Binary73.F1E7.fs5 = true := by decide +kernel
theorem scan5_12b : groupOK es12b Binary73.F1E7.fs5 = true := by decide +kernel
theorem scan5_13a : groupOK es13a Binary73.F1E7.fs5 = true := by decide +kernel
theorem scan5_13b : groupOK es13b Binary73.F1E7.fs5 = true := by decide +kernel
theorem scan5_24a : groupOK es24a Binary73.F1E7.fs5 = true := by decide +kernel
theorem scan5_24b : groupOK es24b Binary73.F1E7.fs5 = true := by decide +kernel

theorem group5 : groupOK blocks.flatten Binary73.F1E7.fs5 = true :=
  join_blocks Binary73.F1E7.fs5 scan5_12a scan5_12b scan5_13a scan5_13b scan5_24a scan5_24b

theorem scan6_12a : groupOK es12a Binary73.F1E7.fs6 = true := by decide +kernel
theorem scan6_12b : groupOK es12b Binary73.F1E7.fs6 = true := by decide +kernel
theorem scan6_13a : groupOK es13a Binary73.F1E7.fs6 = true := by decide +kernel
theorem scan6_13b : groupOK es13b Binary73.F1E7.fs6 = true := by decide +kernel
theorem scan6_24a : groupOK es24a Binary73.F1E7.fs6 = true := by decide +kernel
theorem scan6_24b : groupOK es24b Binary73.F1E7.fs6 = true := by decide +kernel

theorem group6 : groupOK blocks.flatten Binary73.F1E7.fs6 = true :=
  join_blocks Binary73.F1E7.fs6 scan6_12a scan6_12b scan6_13a scan6_13b scan6_24a scan6_24b

theorem scan7_12a : groupOK es12a Binary73.F1E7.fs7 = true := by decide +kernel
theorem scan7_12b : groupOK es12b Binary73.F1E7.fs7 = true := by decide +kernel
theorem scan7_13a : groupOK es13a Binary73.F1E7.fs7 = true := by decide +kernel
theorem scan7_13b : groupOK es13b Binary73.F1E7.fs7 = true := by decide +kernel
theorem scan7_24a : groupOK es24a Binary73.F1E7.fs7 = true := by decide +kernel
theorem scan7_24b : groupOK es24b Binary73.F1E7.fs7 = true := by decide +kernel

theorem group7 : groupOK blocks.flatten Binary73.F1E7.fs7 = true :=
  join_blocks Binary73.F1E7.fs7 scan7_12a scan7_12b scan7_13a scan7_13b scan7_24a scan7_24b

theorem scan8_12a : groupOK es12a Binary73.F1E7.fs8 = true := by decide +kernel
theorem scan8_12b : groupOK es12b Binary73.F1E7.fs8 = true := by decide +kernel
theorem scan8_13a : groupOK es13a Binary73.F1E7.fs8 = true := by decide +kernel
theorem scan8_13b : groupOK es13b Binary73.F1E7.fs8 = true := by decide +kernel
theorem scan8_24a : groupOK es24a Binary73.F1E7.fs8 = true := by decide +kernel
theorem scan8_24b : groupOK es24b Binary73.F1E7.fs8 = true := by decide +kernel

theorem group8 : groupOK blocks.flatten Binary73.F1E7.fs8 = true :=
  join_blocks Binary73.F1E7.fs8 scan8_12a scan8_12b scan8_13a scan8_13b scan8_24a scan8_24b

#check Binary73.F1E5.scan5_12a
#check Binary73.F1E5.scan5_12b
#check Binary73.F1E5.scan5_13a
#check Binary73.F1E5.scan5_13b
#check Binary73.F1E5.scan5_24a
#check Binary73.F1E5.scan5_24b
#check Binary73.F1E5.group5
#check Binary73.F1E5.scan6_12a
#check Binary73.F1E5.scan6_12b
#check Binary73.F1E5.scan6_13a
#check Binary73.F1E5.scan6_13b
#check Binary73.F1E5.scan6_24a
#check Binary73.F1E5.scan6_24b
#check Binary73.F1E5.group6
#check Binary73.F1E5.scan7_12a
#check Binary73.F1E5.scan7_12b
#check Binary73.F1E5.scan7_13a
#check Binary73.F1E5.scan7_13b
#check Binary73.F1E5.scan7_24a
#check Binary73.F1E5.scan7_24b
#check Binary73.F1E5.group7
#check Binary73.F1E5.scan8_12a
#check Binary73.F1E5.scan8_12b
#check Binary73.F1E5.scan8_13a
#check Binary73.F1E5.scan8_13b
#check Binary73.F1E5.scan8_24a
#check Binary73.F1E5.scan8_24b
#check Binary73.F1E5.group8

#print axioms Binary73.F1E5.scan5_12a
#print axioms Binary73.F1E5.scan5_12b
#print axioms Binary73.F1E5.scan5_13a
#print axioms Binary73.F1E5.scan5_13b
#print axioms Binary73.F1E5.scan5_24a
#print axioms Binary73.F1E5.scan5_24b
#print axioms Binary73.F1E5.group5
#print axioms Binary73.F1E5.scan6_12a
#print axioms Binary73.F1E5.scan6_12b
#print axioms Binary73.F1E5.scan6_13a
#print axioms Binary73.F1E5.scan6_13b
#print axioms Binary73.F1E5.scan6_24a
#print axioms Binary73.F1E5.scan6_24b
#print axioms Binary73.F1E5.group6
#print axioms Binary73.F1E5.scan7_12a
#print axioms Binary73.F1E5.scan7_12b
#print axioms Binary73.F1E5.scan7_13a
#print axioms Binary73.F1E5.scan7_13b
#print axioms Binary73.F1E5.scan7_24a
#print axioms Binary73.F1E5.scan7_24b
#print axioms Binary73.F1E5.group7
#print axioms Binary73.F1E5.scan8_12a
#print axioms Binary73.F1E5.scan8_12b
#print axioms Binary73.F1E5.scan8_13a
#print axioms Binary73.F1E5.scan8_13b
#print axioms Binary73.F1E5.scan8_24a
#print axioms Binary73.F1E5.scan8_24b
#print axioms Binary73.F1E5.group8

end Binary73.F1E5
