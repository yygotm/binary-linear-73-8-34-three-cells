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

theorem scan50_123 : groupOK es123 Binary73.F1E7.fs50 = true := by decide +kernel
theorem scan50_124 : groupOK es124 Binary73.F1E7.fs50 = true := by decide +kernel
theorem scan50_125 : groupOK es125 Binary73.F1E7.fs50 = true := by decide +kernel
theorem scan50_135 : groupOK es135 Binary73.F1E7.fs50 = true := by decide +kernel
theorem scan50_246 : groupOK es246 Binary73.F1E7.fs50 = true := by decide +kernel

theorem group50 : groupOK blocks.flatten Binary73.F1E7.fs50 = true :=
  join_blocks Binary73.F1E7.fs50 scan50_123 scan50_124 scan50_125 scan50_135 scan50_246

theorem scan51_123 : groupOK es123 Binary73.F1E7.fs51 = true := by decide +kernel
theorem scan51_124 : groupOK es124 Binary73.F1E7.fs51 = true := by decide +kernel
theorem scan51_125 : groupOK es125 Binary73.F1E7.fs51 = true := by decide +kernel
theorem scan51_135 : groupOK es135 Binary73.F1E7.fs51 = true := by decide +kernel
theorem scan51_246 : groupOK es246 Binary73.F1E7.fs51 = true := by decide +kernel

theorem group51 : groupOK blocks.flatten Binary73.F1E7.fs51 = true :=
  join_blocks Binary73.F1E7.fs51 scan51_123 scan51_124 scan51_125 scan51_135 scan51_246

theorem scan52_123 : groupOK es123 Binary73.F1E7.fs52 = true := by decide +kernel
theorem scan52_124 : groupOK es124 Binary73.F1E7.fs52 = true := by decide +kernel
theorem scan52_125 : groupOK es125 Binary73.F1E7.fs52 = true := by decide +kernel
theorem scan52_135 : groupOK es135 Binary73.F1E7.fs52 = true := by decide +kernel
theorem scan52_246 : groupOK es246 Binary73.F1E7.fs52 = true := by decide +kernel

theorem group52 : groupOK blocks.flatten Binary73.F1E7.fs52 = true :=
  join_blocks Binary73.F1E7.fs52 scan52_123 scan52_124 scan52_125 scan52_135 scan52_246

theorem scan53_123 : groupOK es123 Binary73.F1E7.fs53 = true := by decide +kernel
theorem scan53_124 : groupOK es124 Binary73.F1E7.fs53 = true := by decide +kernel
theorem scan53_125 : groupOK es125 Binary73.F1E7.fs53 = true := by decide +kernel
theorem scan53_135 : groupOK es135 Binary73.F1E7.fs53 = true := by decide +kernel
theorem scan53_246 : groupOK es246 Binary73.F1E7.fs53 = true := by decide +kernel

theorem group53 : groupOK blocks.flatten Binary73.F1E7.fs53 = true :=
  join_blocks Binary73.F1E7.fs53 scan53_123 scan53_124 scan53_125 scan53_135 scan53_246

#check Binary73.F1E4.scan50_123
#check Binary73.F1E4.scan50_124
#check Binary73.F1E4.scan50_125
#check Binary73.F1E4.scan50_135
#check Binary73.F1E4.scan50_246
#check Binary73.F1E4.group50
#check Binary73.F1E4.scan51_123
#check Binary73.F1E4.scan51_124
#check Binary73.F1E4.scan51_125
#check Binary73.F1E4.scan51_135
#check Binary73.F1E4.scan51_246
#check Binary73.F1E4.group51
#check Binary73.F1E4.scan52_123
#check Binary73.F1E4.scan52_124
#check Binary73.F1E4.scan52_125
#check Binary73.F1E4.scan52_135
#check Binary73.F1E4.scan52_246
#check Binary73.F1E4.group52
#check Binary73.F1E4.scan53_123
#check Binary73.F1E4.scan53_124
#check Binary73.F1E4.scan53_125
#check Binary73.F1E4.scan53_135
#check Binary73.F1E4.scan53_246
#check Binary73.F1E4.group53

#print axioms Binary73.F1E4.scan50_123
#print axioms Binary73.F1E4.scan50_124
#print axioms Binary73.F1E4.scan50_125
#print axioms Binary73.F1E4.scan50_135
#print axioms Binary73.F1E4.scan50_246
#print axioms Binary73.F1E4.group50
#print axioms Binary73.F1E4.scan51_123
#print axioms Binary73.F1E4.scan51_124
#print axioms Binary73.F1E4.scan51_125
#print axioms Binary73.F1E4.scan51_135
#print axioms Binary73.F1E4.scan51_246
#print axioms Binary73.F1E4.group51
#print axioms Binary73.F1E4.scan52_123
#print axioms Binary73.F1E4.scan52_124
#print axioms Binary73.F1E4.scan52_125
#print axioms Binary73.F1E4.scan52_135
#print axioms Binary73.F1E4.scan52_246
#print axioms Binary73.F1E4.group52
#print axioms Binary73.F1E4.scan53_123
#print axioms Binary73.F1E4.scan53_124
#print axioms Binary73.F1E4.scan53_125
#print axioms Binary73.F1E4.scan53_135
#print axioms Binary73.F1E4.scan53_246
#print axioms Binary73.F1E4.group53

end Binary73.F1E4
