import Binary73.F1Check114
import Binary73.F1ETable114
import Binary73.F1Tables113

namespace Binary73.F1E3
set_option maxHeartbeats 26000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem scan25_123 : groupOK es123 Binary73.F1E7.fs25 = true := by decide +kernel
theorem scan25_124 : groupOK es124 Binary73.F1E7.fs25 = true := by decide +kernel
theorem scan25_125 : groupOK es125 Binary73.F1E7.fs25 = true := by decide +kernel
theorem scan25_135 : groupOK es135 Binary73.F1E7.fs25 = true := by decide +kernel
theorem scan25_246 : groupOK es246 Binary73.F1E7.fs25 = true := by decide +kernel

theorem group25 : groupOK blocks.flatten Binary73.F1E7.fs25 = true :=
  join_blocks Binary73.F1E7.fs25 scan25_123 scan25_124 scan25_125 scan25_135 scan25_246

theorem scan26_123 : groupOK es123 Binary73.F1E7.fs26 = true := by decide +kernel
theorem scan26_124 : groupOK es124 Binary73.F1E7.fs26 = true := by decide +kernel
theorem scan26_125 : groupOK es125 Binary73.F1E7.fs26 = true := by decide +kernel
theorem scan26_135 : groupOK es135 Binary73.F1E7.fs26 = true := by decide +kernel
theorem scan26_246 : groupOK es246 Binary73.F1E7.fs26 = true := by decide +kernel

theorem group26 : groupOK blocks.flatten Binary73.F1E7.fs26 = true :=
  join_blocks Binary73.F1E7.fs26 scan26_123 scan26_124 scan26_125 scan26_135 scan26_246

theorem scan27_123 : groupOK es123 Binary73.F1E7.fs27 = true := by decide +kernel
theorem scan27_124 : groupOK es124 Binary73.F1E7.fs27 = true := by decide +kernel
theorem scan27_125 : groupOK es125 Binary73.F1E7.fs27 = true := by decide +kernel
theorem scan27_135 : groupOK es135 Binary73.F1E7.fs27 = true := by decide +kernel
theorem scan27_246 : groupOK es246 Binary73.F1E7.fs27 = true := by decide +kernel

theorem group27 : groupOK blocks.flatten Binary73.F1E7.fs27 = true :=
  join_blocks Binary73.F1E7.fs27 scan27_123 scan27_124 scan27_125 scan27_135 scan27_246

theorem scan28_123 : groupOK es123 Binary73.F1E7.fs28 = true := by decide +kernel
theorem scan28_124 : groupOK es124 Binary73.F1E7.fs28 = true := by decide +kernel
theorem scan28_125 : groupOK es125 Binary73.F1E7.fs28 = true := by decide +kernel
theorem scan28_135 : groupOK es135 Binary73.F1E7.fs28 = true := by decide +kernel
theorem scan28_246 : groupOK es246 Binary73.F1E7.fs28 = true := by decide +kernel

theorem group28 : groupOK blocks.flatten Binary73.F1E7.fs28 = true :=
  join_blocks Binary73.F1E7.fs28 scan28_123 scan28_124 scan28_125 scan28_135 scan28_246

#check Binary73.F1E3.scan25_123
#check Binary73.F1E3.scan25_124
#check Binary73.F1E3.scan25_125
#check Binary73.F1E3.scan25_135
#check Binary73.F1E3.scan25_246
#check Binary73.F1E3.group25
#check Binary73.F1E3.scan26_123
#check Binary73.F1E3.scan26_124
#check Binary73.F1E3.scan26_125
#check Binary73.F1E3.scan26_135
#check Binary73.F1E3.scan26_246
#check Binary73.F1E3.group26
#check Binary73.F1E3.scan27_123
#check Binary73.F1E3.scan27_124
#check Binary73.F1E3.scan27_125
#check Binary73.F1E3.scan27_135
#check Binary73.F1E3.scan27_246
#check Binary73.F1E3.group27
#check Binary73.F1E3.scan28_123
#check Binary73.F1E3.scan28_124
#check Binary73.F1E3.scan28_125
#check Binary73.F1E3.scan28_135
#check Binary73.F1E3.scan28_246
#check Binary73.F1E3.group28

#print axioms Binary73.F1E3.scan25_123
#print axioms Binary73.F1E3.scan25_124
#print axioms Binary73.F1E3.scan25_125
#print axioms Binary73.F1E3.scan25_135
#print axioms Binary73.F1E3.scan25_246
#print axioms Binary73.F1E3.group25
#print axioms Binary73.F1E3.scan26_123
#print axioms Binary73.F1E3.scan26_124
#print axioms Binary73.F1E3.scan26_125
#print axioms Binary73.F1E3.scan26_135
#print axioms Binary73.F1E3.scan26_246
#print axioms Binary73.F1E3.group26
#print axioms Binary73.F1E3.scan27_123
#print axioms Binary73.F1E3.scan27_124
#print axioms Binary73.F1E3.scan27_125
#print axioms Binary73.F1E3.scan27_135
#print axioms Binary73.F1E3.scan27_246
#print axioms Binary73.F1E3.group27
#print axioms Binary73.F1E3.scan28_123
#print axioms Binary73.F1E3.scan28_124
#print axioms Binary73.F1E3.scan28_125
#print axioms Binary73.F1E3.scan28_135
#print axioms Binary73.F1E3.scan28_246
#print axioms Binary73.F1E3.group28

end Binary73.F1E3
