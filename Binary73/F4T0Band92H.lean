import Binary73.F4Tiles92

namespace Binary73.F4T0

set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

theorem pass_40_0 : bandOK 40 0 = true := by decide +kernel
theorem pass_40_1 : bandOK 40 1 = true := by decide +kernel
theorem pass_40_2 : bandOK 40 2 = true := by decide +kernel
theorem pass_40_3 : bandOK 40 3 = true := by decide +kernel
theorem pass_40_4 : bandOK 40 4 = true := by decide +kernel
theorem pass_40_5 : bandOK 40 5 = true := by decide +kernel
theorem pass_40_6 : bandOK 40 6 = true := by decide +kernel
theorem pass_40_7 : bandOK 40 7 = true := by decide +kernel

theorem row_40 : ByRow 40 :=
  combine pass_40_0 pass_40_1 pass_40_2 pass_40_3 pass_40_4 pass_40_5 pass_40_6 pass_40_7

theorem pass_41_0 : bandOK 41 0 = true := by decide +kernel
theorem pass_41_1 : bandOK 41 1 = true := by decide +kernel
theorem pass_41_2 : bandOK 41 2 = true := by decide +kernel
theorem pass_41_3 : bandOK 41 3 = true := by decide +kernel
theorem pass_41_4 : bandOK 41 4 = true := by decide +kernel
theorem pass_41_5 : bandOK 41 5 = true := by decide +kernel
theorem pass_41_6 : bandOK 41 6 = true := by decide +kernel
theorem pass_41_7 : bandOK 41 7 = true := by decide +kernel

theorem row_41 : ByRow 41 :=
  combine pass_41_0 pass_41_1 pass_41_2 pass_41_3 pass_41_4 pass_41_5 pass_41_6 pass_41_7


#check row_40
#check row_41
#print axioms row_40
#print axioms row_41

end Binary73.F4T0
