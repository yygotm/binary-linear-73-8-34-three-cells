import Binary73.F1Check115
import Binary73.F1ETable115
import Binary73.F1Tables113
import Binary73.F1TableA115
import Binary73.F1TableB115
import Binary73.F1TableC115
import Binary73.F1TableD115
import Binary73.F1TableE115

namespace Binary73.F1E4
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem scan42_123 : groupOK es123 Binary73.F1E7.fs42 = true := by decide +kernel
theorem scan42_124 : groupOK es124 Binary73.F1E7.fs42 = true := by decide +kernel
theorem scan42_125 : groupOK es125 Binary73.F1E7.fs42 = true := by decide +kernel
theorem scan42_135 : groupOK es135 Binary73.F1E7.fs42 = true := by decide +kernel
theorem scan42_246 : groupOK es246 Binary73.F1E7.fs42 = true := by decide +kernel

theorem group42 : groupOK blocks.flatten Binary73.F1E7.fs42 = true :=
  join_blocks Binary73.F1E7.fs42 scan42_123 scan42_124 scan42_125 scan42_135 scan42_246

theorem scan43_123 : groupOK es123 Binary73.F1E7.fs43 = true := by decide +kernel
theorem scan43_124 : groupOK es124 Binary73.F1E7.fs43 = true := by decide +kernel
theorem scan43_125 : groupOK es125 Binary73.F1E7.fs43 = true := by decide +kernel
theorem scan43_135 : groupOK es135 Binary73.F1E7.fs43 = true := by decide +kernel
theorem scan43_246 : groupOK es246 Binary73.F1E7.fs43 = true := by decide +kernel

theorem group43 : groupOK blocks.flatten Binary73.F1E7.fs43 = true :=
  join_blocks Binary73.F1E7.fs43 scan43_123 scan43_124 scan43_125 scan43_135 scan43_246

theorem scan44_123 : groupOK es123 Binary73.F1E7.fs44 = true := by decide +kernel
theorem scan44_124 : groupOK es124 Binary73.F1E7.fs44 = true := by decide +kernel
theorem scan44_125 : groupOK es125 Binary73.F1E7.fs44 = true := by decide +kernel
theorem scan44_135 : groupOK es135 Binary73.F1E7.fs44 = true := by decide +kernel
theorem scan44_246 : groupOK es246 Binary73.F1E7.fs44 = true := by decide +kernel

theorem group44 : groupOK blocks.flatten Binary73.F1E7.fs44 = true :=
  join_blocks Binary73.F1E7.fs44 scan44_123 scan44_124 scan44_125 scan44_135 scan44_246

theorem scan45_123 : groupOK es123 Binary73.F1E7.fs45 = true := by decide +kernel
theorem scan45_124 : groupOK es124 Binary73.F1E7.fs45 = true := by decide +kernel
theorem scan45_125 : groupOK es125 Binary73.F1E7.fs45 = true := by decide +kernel
theorem scan45_135 : groupOK es135 Binary73.F1E7.fs45 = true := by decide +kernel
theorem scan45_246 : groupOK es246 Binary73.F1E7.fs45 = true := by decide +kernel

theorem group45 : groupOK blocks.flatten Binary73.F1E7.fs45 = true :=
  join_blocks Binary73.F1E7.fs45 scan45_123 scan45_124 scan45_125 scan45_135 scan45_246

#check Binary73.F1E4.scan42_123
#check Binary73.F1E4.scan42_124
#check Binary73.F1E4.scan42_125
#check Binary73.F1E4.scan42_135
#check Binary73.F1E4.scan42_246
#check Binary73.F1E4.group42
#check Binary73.F1E4.scan43_123
#check Binary73.F1E4.scan43_124
#check Binary73.F1E4.scan43_125
#check Binary73.F1E4.scan43_135
#check Binary73.F1E4.scan43_246
#check Binary73.F1E4.group43
#check Binary73.F1E4.scan44_123
#check Binary73.F1E4.scan44_124
#check Binary73.F1E4.scan44_125
#check Binary73.F1E4.scan44_135
#check Binary73.F1E4.scan44_246
#check Binary73.F1E4.group44
#check Binary73.F1E4.scan45_123
#check Binary73.F1E4.scan45_124
#check Binary73.F1E4.scan45_125
#check Binary73.F1E4.scan45_135
#check Binary73.F1E4.scan45_246
#check Binary73.F1E4.group45

#print axioms Binary73.F1E4.scan42_123
#print axioms Binary73.F1E4.scan42_124
#print axioms Binary73.F1E4.scan42_125
#print axioms Binary73.F1E4.scan42_135
#print axioms Binary73.F1E4.scan42_246
#print axioms Binary73.F1E4.group42
#print axioms Binary73.F1E4.scan43_123
#print axioms Binary73.F1E4.scan43_124
#print axioms Binary73.F1E4.scan43_125
#print axioms Binary73.F1E4.scan43_135
#print axioms Binary73.F1E4.scan43_246
#print axioms Binary73.F1E4.group43
#print axioms Binary73.F1E4.scan44_123
#print axioms Binary73.F1E4.scan44_124
#print axioms Binary73.F1E4.scan44_125
#print axioms Binary73.F1E4.scan44_135
#print axioms Binary73.F1E4.scan44_246
#print axioms Binary73.F1E4.group44
#print axioms Binary73.F1E4.scan45_123
#print axioms Binary73.F1E4.scan45_124
#print axioms Binary73.F1E4.scan45_125
#print axioms Binary73.F1E4.scan45_135
#print axioms Binary73.F1E4.scan45_246
#print axioms Binary73.F1E4.group45

end Binary73.F1E4
