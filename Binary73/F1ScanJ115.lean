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

theorem scan29_123 : groupOK es123 Binary73.F1E7.fs29 = true := by decide +kernel
theorem scan29_124 : groupOK es124 Binary73.F1E7.fs29 = true := by decide +kernel
theorem scan29_125 : groupOK es125 Binary73.F1E7.fs29 = true := by decide +kernel
theorem scan29_135 : groupOK es135 Binary73.F1E7.fs29 = true := by decide +kernel
theorem scan29_246 : groupOK es246 Binary73.F1E7.fs29 = true := by decide +kernel

theorem group29 : groupOK blocks.flatten Binary73.F1E7.fs29 = true :=
  join_blocks Binary73.F1E7.fs29 scan29_123 scan29_124 scan29_125 scan29_135 scan29_246

theorem scan30_123 : groupOK es123 Binary73.F1E7.fs30 = true := by decide +kernel
theorem scan30_124 : groupOK es124 Binary73.F1E7.fs30 = true := by decide +kernel
theorem scan30_125 : groupOK es125 Binary73.F1E7.fs30 = true := by decide +kernel
theorem scan30_135 : groupOK es135 Binary73.F1E7.fs30 = true := by decide +kernel
theorem scan30_246 : groupOK es246 Binary73.F1E7.fs30 = true := by decide +kernel

theorem group30 : groupOK blocks.flatten Binary73.F1E7.fs30 = true :=
  join_blocks Binary73.F1E7.fs30 scan30_123 scan30_124 scan30_125 scan30_135 scan30_246

theorem scan31_123 : groupOK es123 Binary73.F1E7.fs31 = true := by decide +kernel
theorem scan31_124 : groupOK es124 Binary73.F1E7.fs31 = true := by decide +kernel
theorem scan31_125 : groupOK es125 Binary73.F1E7.fs31 = true := by decide +kernel
theorem scan31_135 : groupOK es135 Binary73.F1E7.fs31 = true := by decide +kernel
theorem scan31_246 : groupOK es246 Binary73.F1E7.fs31 = true := by decide +kernel

theorem group31 : groupOK blocks.flatten Binary73.F1E7.fs31 = true :=
  join_blocks Binary73.F1E7.fs31 scan31_123 scan31_124 scan31_125 scan31_135 scan31_246

theorem scan33_123 : groupOK es123 Binary73.F1E7.fs33 = true := by decide +kernel
theorem scan33_124 : groupOK es124 Binary73.F1E7.fs33 = true := by decide +kernel
theorem scan33_125 : groupOK es125 Binary73.F1E7.fs33 = true := by decide +kernel
theorem scan33_135 : groupOK es135 Binary73.F1E7.fs33 = true := by decide +kernel
theorem scan33_246 : groupOK es246 Binary73.F1E7.fs33 = true := by decide +kernel

theorem group33 : groupOK blocks.flatten Binary73.F1E7.fs33 = true :=
  join_blocks Binary73.F1E7.fs33 scan33_123 scan33_124 scan33_125 scan33_135 scan33_246

#check Binary73.F1E4.scan29_123
#check Binary73.F1E4.scan29_124
#check Binary73.F1E4.scan29_125
#check Binary73.F1E4.scan29_135
#check Binary73.F1E4.scan29_246
#check Binary73.F1E4.group29
#check Binary73.F1E4.scan30_123
#check Binary73.F1E4.scan30_124
#check Binary73.F1E4.scan30_125
#check Binary73.F1E4.scan30_135
#check Binary73.F1E4.scan30_246
#check Binary73.F1E4.group30
#check Binary73.F1E4.scan31_123
#check Binary73.F1E4.scan31_124
#check Binary73.F1E4.scan31_125
#check Binary73.F1E4.scan31_135
#check Binary73.F1E4.scan31_246
#check Binary73.F1E4.group31
#check Binary73.F1E4.scan33_123
#check Binary73.F1E4.scan33_124
#check Binary73.F1E4.scan33_125
#check Binary73.F1E4.scan33_135
#check Binary73.F1E4.scan33_246
#check Binary73.F1E4.group33

#print axioms Binary73.F1E4.scan29_123
#print axioms Binary73.F1E4.scan29_124
#print axioms Binary73.F1E4.scan29_125
#print axioms Binary73.F1E4.scan29_135
#print axioms Binary73.F1E4.scan29_246
#print axioms Binary73.F1E4.group29
#print axioms Binary73.F1E4.scan30_123
#print axioms Binary73.F1E4.scan30_124
#print axioms Binary73.F1E4.scan30_125
#print axioms Binary73.F1E4.scan30_135
#print axioms Binary73.F1E4.scan30_246
#print axioms Binary73.F1E4.group30
#print axioms Binary73.F1E4.scan31_123
#print axioms Binary73.F1E4.scan31_124
#print axioms Binary73.F1E4.scan31_125
#print axioms Binary73.F1E4.scan31_135
#print axioms Binary73.F1E4.scan31_246
#print axioms Binary73.F1E4.group31
#print axioms Binary73.F1E4.scan33_123
#print axioms Binary73.F1E4.scan33_124
#print axioms Binary73.F1E4.scan33_125
#print axioms Binary73.F1E4.scan33_135
#print axioms Binary73.F1E4.scan33_246
#print axioms Binary73.F1E4.group33

end Binary73.F1E4
