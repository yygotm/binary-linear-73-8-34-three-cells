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

theorem scan9_123 : groupOK es123 Binary73.F1E7.fs9 = true := by decide +kernel
theorem scan9_124 : groupOK es124 Binary73.F1E7.fs9 = true := by decide +kernel
theorem scan9_125 : groupOK es125 Binary73.F1E7.fs9 = true := by decide +kernel
theorem scan9_135 : groupOK es135 Binary73.F1E7.fs9 = true := by decide +kernel
theorem scan9_246 : groupOK es246 Binary73.F1E7.fs9 = true := by decide +kernel

theorem group9 : groupOK blocks.flatten Binary73.F1E7.fs9 = true :=
  join_blocks Binary73.F1E7.fs9 scan9_123 scan9_124 scan9_125 scan9_135 scan9_246

theorem scan10_123 : groupOK es123 Binary73.F1E7.fs10 = true := by decide +kernel
theorem scan10_124 : groupOK es124 Binary73.F1E7.fs10 = true := by decide +kernel
theorem scan10_125 : groupOK es125 Binary73.F1E7.fs10 = true := by decide +kernel
theorem scan10_135 : groupOK es135 Binary73.F1E7.fs10 = true := by decide +kernel
theorem scan10_246 : groupOK es246 Binary73.F1E7.fs10 = true := by decide +kernel

theorem group10 : groupOK blocks.flatten Binary73.F1E7.fs10 = true :=
  join_blocks Binary73.F1E7.fs10 scan10_123 scan10_124 scan10_125 scan10_135 scan10_246

theorem scan11_123 : groupOK es123 Binary73.F1E7.fs11 = true := by decide +kernel
theorem scan11_124 : groupOK es124 Binary73.F1E7.fs11 = true := by decide +kernel
theorem scan11_125 : groupOK es125 Binary73.F1E7.fs11 = true := by decide +kernel
theorem scan11_135 : groupOK es135 Binary73.F1E7.fs11 = true := by decide +kernel
theorem scan11_246 : groupOK es246 Binary73.F1E7.fs11 = true := by decide +kernel

theorem group11 : groupOK blocks.flatten Binary73.F1E7.fs11 = true :=
  join_blocks Binary73.F1E7.fs11 scan11_123 scan11_124 scan11_125 scan11_135 scan11_246

theorem scan12_123 : groupOK es123 Binary73.F1E7.fs12 = true := by decide +kernel
theorem scan12_124 : groupOK es124 Binary73.F1E7.fs12 = true := by decide +kernel
theorem scan12_125 : groupOK es125 Binary73.F1E7.fs12 = true := by decide +kernel
theorem scan12_135 : groupOK es135 Binary73.F1E7.fs12 = true := by decide +kernel
theorem scan12_246 : groupOK es246 Binary73.F1E7.fs12 = true := by decide +kernel

theorem group12 : groupOK blocks.flatten Binary73.F1E7.fs12 = true :=
  join_blocks Binary73.F1E7.fs12 scan12_123 scan12_124 scan12_125 scan12_135 scan12_246

#check Binary73.F1E4.scan9_123
#check Binary73.F1E4.scan9_124
#check Binary73.F1E4.scan9_125
#check Binary73.F1E4.scan9_135
#check Binary73.F1E4.scan9_246
#check Binary73.F1E4.group9
#check Binary73.F1E4.scan10_123
#check Binary73.F1E4.scan10_124
#check Binary73.F1E4.scan10_125
#check Binary73.F1E4.scan10_135
#check Binary73.F1E4.scan10_246
#check Binary73.F1E4.group10
#check Binary73.F1E4.scan11_123
#check Binary73.F1E4.scan11_124
#check Binary73.F1E4.scan11_125
#check Binary73.F1E4.scan11_135
#check Binary73.F1E4.scan11_246
#check Binary73.F1E4.group11
#check Binary73.F1E4.scan12_123
#check Binary73.F1E4.scan12_124
#check Binary73.F1E4.scan12_125
#check Binary73.F1E4.scan12_135
#check Binary73.F1E4.scan12_246
#check Binary73.F1E4.group12

#print axioms Binary73.F1E4.scan9_123
#print axioms Binary73.F1E4.scan9_124
#print axioms Binary73.F1E4.scan9_125
#print axioms Binary73.F1E4.scan9_135
#print axioms Binary73.F1E4.scan9_246
#print axioms Binary73.F1E4.group9
#print axioms Binary73.F1E4.scan10_123
#print axioms Binary73.F1E4.scan10_124
#print axioms Binary73.F1E4.scan10_125
#print axioms Binary73.F1E4.scan10_135
#print axioms Binary73.F1E4.scan10_246
#print axioms Binary73.F1E4.group10
#print axioms Binary73.F1E4.scan11_123
#print axioms Binary73.F1E4.scan11_124
#print axioms Binary73.F1E4.scan11_125
#print axioms Binary73.F1E4.scan11_135
#print axioms Binary73.F1E4.scan11_246
#print axioms Binary73.F1E4.group11
#print axioms Binary73.F1E4.scan12_123
#print axioms Binary73.F1E4.scan12_124
#print axioms Binary73.F1E4.scan12_125
#print axioms Binary73.F1E4.scan12_135
#print axioms Binary73.F1E4.scan12_246
#print axioms Binary73.F1E4.group12

end Binary73.F1E4
