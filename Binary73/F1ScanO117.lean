import Binary73.F1Check117
import Binary73.F1ETable117
import Binary73.F1Tables113
import Binary73.F1TableA117
import Binary73.F1TableB117
import Binary73.F1TableC117
import Binary73.F1TableD117
import Binary73.F1TableE117
import Binary73.F1TableF117
import Binary73.F1TableG117
import Binary73.F1TableH117

namespace Binary73.F1E6
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem scan50_1a : groupOK es1a Binary73.F1E7.fs50 = true := by decide +kernel
theorem scan50_1b : groupOK es1b Binary73.F1E7.fs50 = true := by decide +kernel
theorem scan50_1c : groupOK es1c Binary73.F1E7.fs50 = true := by decide +kernel
theorem scan50_1d : groupOK es1d Binary73.F1E7.fs50 = true := by decide +kernel
theorem scan50_2a : groupOK es2a Binary73.F1E7.fs50 = true := by decide +kernel
theorem scan50_2b : groupOK es2b Binary73.F1E7.fs50 = true := by decide +kernel
theorem scan50_2c : groupOK es2c Binary73.F1E7.fs50 = true := by decide +kernel
theorem scan50_2d : groupOK es2d Binary73.F1E7.fs50 = true := by decide +kernel

theorem group50 : groupOK blocks.flatten Binary73.F1E7.fs50 = true :=
  join_blocks Binary73.F1E7.fs50 scan50_1a scan50_1b scan50_1c scan50_1d scan50_2a scan50_2b scan50_2c scan50_2d

theorem scan51_1a : groupOK es1a Binary73.F1E7.fs51 = true := by decide +kernel
theorem scan51_1b : groupOK es1b Binary73.F1E7.fs51 = true := by decide +kernel
theorem scan51_1c : groupOK es1c Binary73.F1E7.fs51 = true := by decide +kernel
theorem scan51_1d : groupOK es1d Binary73.F1E7.fs51 = true := by decide +kernel
theorem scan51_2a : groupOK es2a Binary73.F1E7.fs51 = true := by decide +kernel
theorem scan51_2b : groupOK es2b Binary73.F1E7.fs51 = true := by decide +kernel
theorem scan51_2c : groupOK es2c Binary73.F1E7.fs51 = true := by decide +kernel
theorem scan51_2d : groupOK es2d Binary73.F1E7.fs51 = true := by decide +kernel

theorem group51 : groupOK blocks.flatten Binary73.F1E7.fs51 = true :=
  join_blocks Binary73.F1E7.fs51 scan51_1a scan51_1b scan51_1c scan51_1d scan51_2a scan51_2b scan51_2c scan51_2d

theorem scan52_1a : groupOK es1a Binary73.F1E7.fs52 = true := by decide +kernel
theorem scan52_1b : groupOK es1b Binary73.F1E7.fs52 = true := by decide +kernel
theorem scan52_1c : groupOK es1c Binary73.F1E7.fs52 = true := by decide +kernel
theorem scan52_1d : groupOK es1d Binary73.F1E7.fs52 = true := by decide +kernel
theorem scan52_2a : groupOK es2a Binary73.F1E7.fs52 = true := by decide +kernel
theorem scan52_2b : groupOK es2b Binary73.F1E7.fs52 = true := by decide +kernel
theorem scan52_2c : groupOK es2c Binary73.F1E7.fs52 = true := by decide +kernel
theorem scan52_2d : groupOK es2d Binary73.F1E7.fs52 = true := by decide +kernel

theorem group52 : groupOK blocks.flatten Binary73.F1E7.fs52 = true :=
  join_blocks Binary73.F1E7.fs52 scan52_1a scan52_1b scan52_1c scan52_1d scan52_2a scan52_2b scan52_2c scan52_2d

theorem scan53_1a : groupOK es1a Binary73.F1E7.fs53 = true := by decide +kernel
theorem scan53_1b : groupOK es1b Binary73.F1E7.fs53 = true := by decide +kernel
theorem scan53_1c : groupOK es1c Binary73.F1E7.fs53 = true := by decide +kernel
theorem scan53_1d : groupOK es1d Binary73.F1E7.fs53 = true := by decide +kernel
theorem scan53_2a : groupOK es2a Binary73.F1E7.fs53 = true := by decide +kernel
theorem scan53_2b : groupOK es2b Binary73.F1E7.fs53 = true := by decide +kernel
theorem scan53_2c : groupOK es2c Binary73.F1E7.fs53 = true := by decide +kernel
theorem scan53_2d : groupOK es2d Binary73.F1E7.fs53 = true := by decide +kernel

theorem group53 : groupOK blocks.flatten Binary73.F1E7.fs53 = true :=
  join_blocks Binary73.F1E7.fs53 scan53_1a scan53_1b scan53_1c scan53_1d scan53_2a scan53_2b scan53_2c scan53_2d

#check Binary73.F1E6.scan50_1a
#check Binary73.F1E6.scan50_1b
#check Binary73.F1E6.scan50_1c
#check Binary73.F1E6.scan50_1d
#check Binary73.F1E6.scan50_2a
#check Binary73.F1E6.scan50_2b
#check Binary73.F1E6.scan50_2c
#check Binary73.F1E6.scan50_2d
#check Binary73.F1E6.group50
#check Binary73.F1E6.scan51_1a
#check Binary73.F1E6.scan51_1b
#check Binary73.F1E6.scan51_1c
#check Binary73.F1E6.scan51_1d
#check Binary73.F1E6.scan51_2a
#check Binary73.F1E6.scan51_2b
#check Binary73.F1E6.scan51_2c
#check Binary73.F1E6.scan51_2d
#check Binary73.F1E6.group51
#check Binary73.F1E6.scan52_1a
#check Binary73.F1E6.scan52_1b
#check Binary73.F1E6.scan52_1c
#check Binary73.F1E6.scan52_1d
#check Binary73.F1E6.scan52_2a
#check Binary73.F1E6.scan52_2b
#check Binary73.F1E6.scan52_2c
#check Binary73.F1E6.scan52_2d
#check Binary73.F1E6.group52
#check Binary73.F1E6.scan53_1a
#check Binary73.F1E6.scan53_1b
#check Binary73.F1E6.scan53_1c
#check Binary73.F1E6.scan53_1d
#check Binary73.F1E6.scan53_2a
#check Binary73.F1E6.scan53_2b
#check Binary73.F1E6.scan53_2c
#check Binary73.F1E6.scan53_2d
#check Binary73.F1E6.group53

#print axioms Binary73.F1E6.scan50_1a
#print axioms Binary73.F1E6.scan50_1b
#print axioms Binary73.F1E6.scan50_1c
#print axioms Binary73.F1E6.scan50_1d
#print axioms Binary73.F1E6.scan50_2a
#print axioms Binary73.F1E6.scan50_2b
#print axioms Binary73.F1E6.scan50_2c
#print axioms Binary73.F1E6.scan50_2d
#print axioms Binary73.F1E6.group50
#print axioms Binary73.F1E6.scan51_1a
#print axioms Binary73.F1E6.scan51_1b
#print axioms Binary73.F1E6.scan51_1c
#print axioms Binary73.F1E6.scan51_1d
#print axioms Binary73.F1E6.scan51_2a
#print axioms Binary73.F1E6.scan51_2b
#print axioms Binary73.F1E6.scan51_2c
#print axioms Binary73.F1E6.scan51_2d
#print axioms Binary73.F1E6.group51
#print axioms Binary73.F1E6.scan52_1a
#print axioms Binary73.F1E6.scan52_1b
#print axioms Binary73.F1E6.scan52_1c
#print axioms Binary73.F1E6.scan52_1d
#print axioms Binary73.F1E6.scan52_2a
#print axioms Binary73.F1E6.scan52_2b
#print axioms Binary73.F1E6.scan52_2c
#print axioms Binary73.F1E6.scan52_2d
#print axioms Binary73.F1E6.group52
#print axioms Binary73.F1E6.scan53_1a
#print axioms Binary73.F1E6.scan53_1b
#print axioms Binary73.F1E6.scan53_1c
#print axioms Binary73.F1E6.scan53_1d
#print axioms Binary73.F1E6.scan53_2a
#print axioms Binary73.F1E6.scan53_2b
#print axioms Binary73.F1E6.scan53_2c
#print axioms Binary73.F1E6.scan53_2d
#print axioms Binary73.F1E6.group53

end Binary73.F1E6
