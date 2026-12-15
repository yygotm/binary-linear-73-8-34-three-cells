import Binary73.F4Tiles92

namespace Binary73.F4T0

set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

theorem pass_42_0 : bandOK 42 0 = true := by decide +kernel
theorem pass_42_1 : bandOK 42 1 = true := by decide +kernel
theorem pass_42_2 : bandOK 42 2 = true := by decide +kernel
theorem pass_42_3 : bandOK 42 3 = true := by decide +kernel
theorem pass_42_4 : bandOK 42 4 = true := by decide +kernel
theorem pass_42_5 : bandOK 42 5 = true := by decide +kernel
theorem pass_42_6 : bandOK 42 6 = true := by decide +kernel
theorem pass_42_7 : bandOK 42 7 = true := by decide +kernel

theorem row_42 : ByRow 42 :=
  combine pass_42_0 pass_42_1 pass_42_2 pass_42_3 pass_42_4 pass_42_5 pass_42_6 pass_42_7

theorem pass_43_0 : bandOK 43 0 = true := by decide +kernel
theorem pass_43_1 : bandOK 43 1 = true := by decide +kernel
theorem pass_43_2 : bandOK 43 2 = true := by decide +kernel
theorem pass_43_3 : bandOK 43 3 = true := by decide +kernel
theorem pass_43_4 : bandOK 43 4 = true := by decide +kernel
theorem pass_43_5 : bandOK 43 5 = true := by decide +kernel
theorem pass_43_6 : bandOK 43 6 = true := by decide +kernel
theorem pass_43_7 : bandOK 43 7 = true := by decide +kernel

theorem row_43 : ByRow 43 :=
  combine pass_43_0 pass_43_1 pass_43_2 pass_43_3 pass_43_4 pass_43_5 pass_43_6 pass_43_7


#check row_42
#check row_43
#print axioms row_42
#print axioms row_43

end Binary73.F4T0
