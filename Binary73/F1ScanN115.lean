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

theorem scan46_123 : groupOK es123 Binary73.F1E7.fs46 = true := by decide +kernel
theorem scan46_124 : groupOK es124 Binary73.F1E7.fs46 = true := by decide +kernel
theorem scan46_125 : groupOK es125 Binary73.F1E7.fs46 = true := by decide +kernel
theorem scan46_135 : groupOK es135 Binary73.F1E7.fs46 = true := by decide +kernel
theorem scan46_246 : groupOK es246 Binary73.F1E7.fs46 = true := by decide +kernel

theorem group46 : groupOK blocks.flatten Binary73.F1E7.fs46 = true :=
  join_blocks Binary73.F1E7.fs46 scan46_123 scan46_124 scan46_125 scan46_135 scan46_246

theorem scan47_123 : groupOK es123 Binary73.F1E7.fs47 = true := by decide +kernel
theorem scan47_124 : groupOK es124 Binary73.F1E7.fs47 = true := by decide +kernel
theorem scan47_125 : groupOK es125 Binary73.F1E7.fs47 = true := by decide +kernel
theorem scan47_135 : groupOK es135 Binary73.F1E7.fs47 = true := by decide +kernel
theorem scan47_246 : groupOK es246 Binary73.F1E7.fs47 = true := by decide +kernel

theorem group47 : groupOK blocks.flatten Binary73.F1E7.fs47 = true :=
  join_blocks Binary73.F1E7.fs47 scan47_123 scan47_124 scan47_125 scan47_135 scan47_246

theorem scan48_123 : groupOK es123 Binary73.F1E7.fs48 = true := by decide +kernel
theorem scan48_124 : groupOK es124 Binary73.F1E7.fs48 = true := by decide +kernel
theorem scan48_125 : groupOK es125 Binary73.F1E7.fs48 = true := by decide +kernel
theorem scan48_135 : groupOK es135 Binary73.F1E7.fs48 = true := by decide +kernel
theorem scan48_246 : groupOK es246 Binary73.F1E7.fs48 = true := by decide +kernel

theorem group48 : groupOK blocks.flatten Binary73.F1E7.fs48 = true :=
  join_blocks Binary73.F1E7.fs48 scan48_123 scan48_124 scan48_125 scan48_135 scan48_246

theorem scan49_123 : groupOK es123 Binary73.F1E7.fs49 = true := by decide +kernel
theorem scan49_124 : groupOK es124 Binary73.F1E7.fs49 = true := by decide +kernel
theorem scan49_125 : groupOK es125 Binary73.F1E7.fs49 = true := by decide +kernel
theorem scan49_135 : groupOK es135 Binary73.F1E7.fs49 = true := by decide +kernel
theorem scan49_246 : groupOK es246 Binary73.F1E7.fs49 = true := by decide +kernel

theorem group49 : groupOK blocks.flatten Binary73.F1E7.fs49 = true :=
  join_blocks Binary73.F1E7.fs49 scan49_123 scan49_124 scan49_125 scan49_135 scan49_246

#check Binary73.F1E4.scan46_123
#check Binary73.F1E4.scan46_124
#check Binary73.F1E4.scan46_125
#check Binary73.F1E4.scan46_135
#check Binary73.F1E4.scan46_246
#check Binary73.F1E4.group46
#check Binary73.F1E4.scan47_123
#check Binary73.F1E4.scan47_124
#check Binary73.F1E4.scan47_125
#check Binary73.F1E4.scan47_135
#check Binary73.F1E4.scan47_246
#check Binary73.F1E4.group47
#check Binary73.F1E4.scan48_123
#check Binary73.F1E4.scan48_124
#check Binary73.F1E4.scan48_125
#check Binary73.F1E4.scan48_135
#check Binary73.F1E4.scan48_246
#check Binary73.F1E4.group48
#check Binary73.F1E4.scan49_123
#check Binary73.F1E4.scan49_124
#check Binary73.F1E4.scan49_125
#check Binary73.F1E4.scan49_135
#check Binary73.F1E4.scan49_246
#check Binary73.F1E4.group49

#print axioms Binary73.F1E4.scan46_123
#print axioms Binary73.F1E4.scan46_124
#print axioms Binary73.F1E4.scan46_125
#print axioms Binary73.F1E4.scan46_135
#print axioms Binary73.F1E4.scan46_246
#print axioms Binary73.F1E4.group46
#print axioms Binary73.F1E4.scan47_123
#print axioms Binary73.F1E4.scan47_124
#print axioms Binary73.F1E4.scan47_125
#print axioms Binary73.F1E4.scan47_135
#print axioms Binary73.F1E4.scan47_246
#print axioms Binary73.F1E4.group47
#print axioms Binary73.F1E4.scan48_123
#print axioms Binary73.F1E4.scan48_124
#print axioms Binary73.F1E4.scan48_125
#print axioms Binary73.F1E4.scan48_135
#print axioms Binary73.F1E4.scan48_246
#print axioms Binary73.F1E4.group48
#print axioms Binary73.F1E4.scan49_123
#print axioms Binary73.F1E4.scan49_124
#print axioms Binary73.F1E4.scan49_125
#print axioms Binary73.F1E4.scan49_135
#print axioms Binary73.F1E4.scan49_246
#print axioms Binary73.F1E4.group49

end Binary73.F1E4
