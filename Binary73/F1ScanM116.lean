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

theorem scan42_12a : groupOK es12a Binary73.F1E7.fs42 = true := by decide +kernel
theorem scan42_12b : groupOK es12b Binary73.F1E7.fs42 = true := by decide +kernel
theorem scan42_13a : groupOK es13a Binary73.F1E7.fs42 = true := by decide +kernel
theorem scan42_13b : groupOK es13b Binary73.F1E7.fs42 = true := by decide +kernel
theorem scan42_24a : groupOK es24a Binary73.F1E7.fs42 = true := by decide +kernel
theorem scan42_24b : groupOK es24b Binary73.F1E7.fs42 = true := by decide +kernel

theorem group42 : groupOK blocks.flatten Binary73.F1E7.fs42 = true :=
  join_blocks Binary73.F1E7.fs42 scan42_12a scan42_12b scan42_13a scan42_13b scan42_24a scan42_24b

theorem scan43_12a : groupOK es12a Binary73.F1E7.fs43 = true := by decide +kernel
theorem scan43_12b : groupOK es12b Binary73.F1E7.fs43 = true := by decide +kernel
theorem scan43_13a : groupOK es13a Binary73.F1E7.fs43 = true := by decide +kernel
theorem scan43_13b : groupOK es13b Binary73.F1E7.fs43 = true := by decide +kernel
theorem scan43_24a : groupOK es24a Binary73.F1E7.fs43 = true := by decide +kernel
theorem scan43_24b : groupOK es24b Binary73.F1E7.fs43 = true := by decide +kernel

theorem group43 : groupOK blocks.flatten Binary73.F1E7.fs43 = true :=
  join_blocks Binary73.F1E7.fs43 scan43_12a scan43_12b scan43_13a scan43_13b scan43_24a scan43_24b

theorem scan44_12a : groupOK es12a Binary73.F1E7.fs44 = true := by decide +kernel
theorem scan44_12b : groupOK es12b Binary73.F1E7.fs44 = true := by decide +kernel
theorem scan44_13a : groupOK es13a Binary73.F1E7.fs44 = true := by decide +kernel
theorem scan44_13b : groupOK es13b Binary73.F1E7.fs44 = true := by decide +kernel
theorem scan44_24a : groupOK es24a Binary73.F1E7.fs44 = true := by decide +kernel
theorem scan44_24b : groupOK es24b Binary73.F1E7.fs44 = true := by decide +kernel

theorem group44 : groupOK blocks.flatten Binary73.F1E7.fs44 = true :=
  join_blocks Binary73.F1E7.fs44 scan44_12a scan44_12b scan44_13a scan44_13b scan44_24a scan44_24b

theorem scan45_12a : groupOK es12a Binary73.F1E7.fs45 = true := by decide +kernel
theorem scan45_12b : groupOK es12b Binary73.F1E7.fs45 = true := by decide +kernel
theorem scan45_13a : groupOK es13a Binary73.F1E7.fs45 = true := by decide +kernel
theorem scan45_13b : groupOK es13b Binary73.F1E7.fs45 = true := by decide +kernel
theorem scan45_24a : groupOK es24a Binary73.F1E7.fs45 = true := by decide +kernel
theorem scan45_24b : groupOK es24b Binary73.F1E7.fs45 = true := by decide +kernel

theorem group45 : groupOK blocks.flatten Binary73.F1E7.fs45 = true :=
  join_blocks Binary73.F1E7.fs45 scan45_12a scan45_12b scan45_13a scan45_13b scan45_24a scan45_24b

#check Binary73.F1E5.scan42_12a
#check Binary73.F1E5.scan42_12b
#check Binary73.F1E5.scan42_13a
#check Binary73.F1E5.scan42_13b
#check Binary73.F1E5.scan42_24a
#check Binary73.F1E5.scan42_24b
#check Binary73.F1E5.group42
#check Binary73.F1E5.scan43_12a
#check Binary73.F1E5.scan43_12b
#check Binary73.F1E5.scan43_13a
#check Binary73.F1E5.scan43_13b
#check Binary73.F1E5.scan43_24a
#check Binary73.F1E5.scan43_24b
#check Binary73.F1E5.group43
#check Binary73.F1E5.scan44_12a
#check Binary73.F1E5.scan44_12b
#check Binary73.F1E5.scan44_13a
#check Binary73.F1E5.scan44_13b
#check Binary73.F1E5.scan44_24a
#check Binary73.F1E5.scan44_24b
#check Binary73.F1E5.group44
#check Binary73.F1E5.scan45_12a
#check Binary73.F1E5.scan45_12b
#check Binary73.F1E5.scan45_13a
#check Binary73.F1E5.scan45_13b
#check Binary73.F1E5.scan45_24a
#check Binary73.F1E5.scan45_24b
#check Binary73.F1E5.group45

#print axioms Binary73.F1E5.scan42_12a
#print axioms Binary73.F1E5.scan42_12b
#print axioms Binary73.F1E5.scan42_13a
#print axioms Binary73.F1E5.scan42_13b
#print axioms Binary73.F1E5.scan42_24a
#print axioms Binary73.F1E5.scan42_24b
#print axioms Binary73.F1E5.group42
#print axioms Binary73.F1E5.scan43_12a
#print axioms Binary73.F1E5.scan43_12b
#print axioms Binary73.F1E5.scan43_13a
#print axioms Binary73.F1E5.scan43_13b
#print axioms Binary73.F1E5.scan43_24a
#print axioms Binary73.F1E5.scan43_24b
#print axioms Binary73.F1E5.group43
#print axioms Binary73.F1E5.scan44_12a
#print axioms Binary73.F1E5.scan44_12b
#print axioms Binary73.F1E5.scan44_13a
#print axioms Binary73.F1E5.scan44_13b
#print axioms Binary73.F1E5.scan44_24a
#print axioms Binary73.F1E5.scan44_24b
#print axioms Binary73.F1E5.group44
#print axioms Binary73.F1E5.scan45_12a
#print axioms Binary73.F1E5.scan45_12b
#print axioms Binary73.F1E5.scan45_13a
#print axioms Binary73.F1E5.scan45_13b
#print axioms Binary73.F1E5.scan45_24a
#print axioms Binary73.F1E5.scan45_24b
#print axioms Binary73.F1E5.group45

end Binary73.F1E5
