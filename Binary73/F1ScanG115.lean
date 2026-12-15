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

theorem scan17_123 : groupOK es123 Binary73.F1E7.fs17 = true := by decide +kernel
theorem scan17_124 : groupOK es124 Binary73.F1E7.fs17 = true := by decide +kernel
theorem scan17_125 : groupOK es125 Binary73.F1E7.fs17 = true := by decide +kernel
theorem scan17_135 : groupOK es135 Binary73.F1E7.fs17 = true := by decide +kernel
theorem scan17_246 : groupOK es246 Binary73.F1E7.fs17 = true := by decide +kernel

theorem group17 : groupOK blocks.flatten Binary73.F1E7.fs17 = true :=
  join_blocks Binary73.F1E7.fs17 scan17_123 scan17_124 scan17_125 scan17_135 scan17_246

theorem scan18_123 : groupOK es123 Binary73.F1E7.fs18 = true := by decide +kernel
theorem scan18_124 : groupOK es124 Binary73.F1E7.fs18 = true := by decide +kernel
theorem scan18_125 : groupOK es125 Binary73.F1E7.fs18 = true := by decide +kernel
theorem scan18_135 : groupOK es135 Binary73.F1E7.fs18 = true := by decide +kernel
theorem scan18_246 : groupOK es246 Binary73.F1E7.fs18 = true := by decide +kernel

theorem group18 : groupOK blocks.flatten Binary73.F1E7.fs18 = true :=
  join_blocks Binary73.F1E7.fs18 scan18_123 scan18_124 scan18_125 scan18_135 scan18_246

theorem scan19_123 : groupOK es123 Binary73.F1E7.fs19 = true := by decide +kernel
theorem scan19_124 : groupOK es124 Binary73.F1E7.fs19 = true := by decide +kernel
theorem scan19_125 : groupOK es125 Binary73.F1E7.fs19 = true := by decide +kernel
theorem scan19_135 : groupOK es135 Binary73.F1E7.fs19 = true := by decide +kernel
theorem scan19_246 : groupOK es246 Binary73.F1E7.fs19 = true := by decide +kernel

theorem group19 : groupOK blocks.flatten Binary73.F1E7.fs19 = true :=
  join_blocks Binary73.F1E7.fs19 scan19_123 scan19_124 scan19_125 scan19_135 scan19_246

theorem scan20_123 : groupOK es123 Binary73.F1E7.fs20 = true := by decide +kernel
theorem scan20_124 : groupOK es124 Binary73.F1E7.fs20 = true := by decide +kernel
theorem scan20_125 : groupOK es125 Binary73.F1E7.fs20 = true := by decide +kernel
theorem scan20_135 : groupOK es135 Binary73.F1E7.fs20 = true := by decide +kernel
theorem scan20_246 : groupOK es246 Binary73.F1E7.fs20 = true := by decide +kernel

theorem group20 : groupOK blocks.flatten Binary73.F1E7.fs20 = true :=
  join_blocks Binary73.F1E7.fs20 scan20_123 scan20_124 scan20_125 scan20_135 scan20_246

#check Binary73.F1E4.scan17_123
#check Binary73.F1E4.scan17_124
#check Binary73.F1E4.scan17_125
#check Binary73.F1E4.scan17_135
#check Binary73.F1E4.scan17_246
#check Binary73.F1E4.group17
#check Binary73.F1E4.scan18_123
#check Binary73.F1E4.scan18_124
#check Binary73.F1E4.scan18_125
#check Binary73.F1E4.scan18_135
#check Binary73.F1E4.scan18_246
#check Binary73.F1E4.group18
#check Binary73.F1E4.scan19_123
#check Binary73.F1E4.scan19_124
#check Binary73.F1E4.scan19_125
#check Binary73.F1E4.scan19_135
#check Binary73.F1E4.scan19_246
#check Binary73.F1E4.group19
#check Binary73.F1E4.scan20_123
#check Binary73.F1E4.scan20_124
#check Binary73.F1E4.scan20_125
#check Binary73.F1E4.scan20_135
#check Binary73.F1E4.scan20_246
#check Binary73.F1E4.group20

#print axioms Binary73.F1E4.scan17_123
#print axioms Binary73.F1E4.scan17_124
#print axioms Binary73.F1E4.scan17_125
#print axioms Binary73.F1E4.scan17_135
#print axioms Binary73.F1E4.scan17_246
#print axioms Binary73.F1E4.group17
#print axioms Binary73.F1E4.scan18_123
#print axioms Binary73.F1E4.scan18_124
#print axioms Binary73.F1E4.scan18_125
#print axioms Binary73.F1E4.scan18_135
#print axioms Binary73.F1E4.scan18_246
#print axioms Binary73.F1E4.group18
#print axioms Binary73.F1E4.scan19_123
#print axioms Binary73.F1E4.scan19_124
#print axioms Binary73.F1E4.scan19_125
#print axioms Binary73.F1E4.scan19_135
#print axioms Binary73.F1E4.scan19_246
#print axioms Binary73.F1E4.group19
#print axioms Binary73.F1E4.scan20_123
#print axioms Binary73.F1E4.scan20_124
#print axioms Binary73.F1E4.scan20_125
#print axioms Binary73.F1E4.scan20_135
#print axioms Binary73.F1E4.scan20_246
#print axioms Binary73.F1E4.group20

end Binary73.F1E4
