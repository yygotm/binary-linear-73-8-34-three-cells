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

theorem scan5_123 : groupOK es123 Binary73.F1E7.fs5 = true := by decide +kernel
theorem scan5_124 : groupOK es124 Binary73.F1E7.fs5 = true := by decide +kernel
theorem scan5_125 : groupOK es125 Binary73.F1E7.fs5 = true := by decide +kernel
theorem scan5_135 : groupOK es135 Binary73.F1E7.fs5 = true := by decide +kernel
theorem scan5_246 : groupOK es246 Binary73.F1E7.fs5 = true := by decide +kernel

theorem group5 : groupOK blocks.flatten Binary73.F1E7.fs5 = true :=
  join_blocks Binary73.F1E7.fs5 scan5_123 scan5_124 scan5_125 scan5_135 scan5_246

theorem scan6_123 : groupOK es123 Binary73.F1E7.fs6 = true := by decide +kernel
theorem scan6_124 : groupOK es124 Binary73.F1E7.fs6 = true := by decide +kernel
theorem scan6_125 : groupOK es125 Binary73.F1E7.fs6 = true := by decide +kernel
theorem scan6_135 : groupOK es135 Binary73.F1E7.fs6 = true := by decide +kernel
theorem scan6_246 : groupOK es246 Binary73.F1E7.fs6 = true := by decide +kernel

theorem group6 : groupOK blocks.flatten Binary73.F1E7.fs6 = true :=
  join_blocks Binary73.F1E7.fs6 scan6_123 scan6_124 scan6_125 scan6_135 scan6_246

theorem scan7_123 : groupOK es123 Binary73.F1E7.fs7 = true := by decide +kernel
theorem scan7_124 : groupOK es124 Binary73.F1E7.fs7 = true := by decide +kernel
theorem scan7_125 : groupOK es125 Binary73.F1E7.fs7 = true := by decide +kernel
theorem scan7_135 : groupOK es135 Binary73.F1E7.fs7 = true := by decide +kernel
theorem scan7_246 : groupOK es246 Binary73.F1E7.fs7 = true := by decide +kernel

theorem group7 : groupOK blocks.flatten Binary73.F1E7.fs7 = true :=
  join_blocks Binary73.F1E7.fs7 scan7_123 scan7_124 scan7_125 scan7_135 scan7_246

theorem scan8_123 : groupOK es123 Binary73.F1E7.fs8 = true := by decide +kernel
theorem scan8_124 : groupOK es124 Binary73.F1E7.fs8 = true := by decide +kernel
theorem scan8_125 : groupOK es125 Binary73.F1E7.fs8 = true := by decide +kernel
theorem scan8_135 : groupOK es135 Binary73.F1E7.fs8 = true := by decide +kernel
theorem scan8_246 : groupOK es246 Binary73.F1E7.fs8 = true := by decide +kernel

theorem group8 : groupOK blocks.flatten Binary73.F1E7.fs8 = true :=
  join_blocks Binary73.F1E7.fs8 scan8_123 scan8_124 scan8_125 scan8_135 scan8_246

#check Binary73.F1E4.scan5_123
#check Binary73.F1E4.scan5_124
#check Binary73.F1E4.scan5_125
#check Binary73.F1E4.scan5_135
#check Binary73.F1E4.scan5_246
#check Binary73.F1E4.group5
#check Binary73.F1E4.scan6_123
#check Binary73.F1E4.scan6_124
#check Binary73.F1E4.scan6_125
#check Binary73.F1E4.scan6_135
#check Binary73.F1E4.scan6_246
#check Binary73.F1E4.group6
#check Binary73.F1E4.scan7_123
#check Binary73.F1E4.scan7_124
#check Binary73.F1E4.scan7_125
#check Binary73.F1E4.scan7_135
#check Binary73.F1E4.scan7_246
#check Binary73.F1E4.group7
#check Binary73.F1E4.scan8_123
#check Binary73.F1E4.scan8_124
#check Binary73.F1E4.scan8_125
#check Binary73.F1E4.scan8_135
#check Binary73.F1E4.scan8_246
#check Binary73.F1E4.group8

#print axioms Binary73.F1E4.scan5_123
#print axioms Binary73.F1E4.scan5_124
#print axioms Binary73.F1E4.scan5_125
#print axioms Binary73.F1E4.scan5_135
#print axioms Binary73.F1E4.scan5_246
#print axioms Binary73.F1E4.group5
#print axioms Binary73.F1E4.scan6_123
#print axioms Binary73.F1E4.scan6_124
#print axioms Binary73.F1E4.scan6_125
#print axioms Binary73.F1E4.scan6_135
#print axioms Binary73.F1E4.scan6_246
#print axioms Binary73.F1E4.group6
#print axioms Binary73.F1E4.scan7_123
#print axioms Binary73.F1E4.scan7_124
#print axioms Binary73.F1E4.scan7_125
#print axioms Binary73.F1E4.scan7_135
#print axioms Binary73.F1E4.scan7_246
#print axioms Binary73.F1E4.group7
#print axioms Binary73.F1E4.scan8_123
#print axioms Binary73.F1E4.scan8_124
#print axioms Binary73.F1E4.scan8_125
#print axioms Binary73.F1E4.scan8_135
#print axioms Binary73.F1E4.scan8_246
#print axioms Binary73.F1E4.group8

end Binary73.F1E4
