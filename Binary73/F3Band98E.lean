import Binary73.F3Bands98

namespace Binary73.F3T0

set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

theorem pass_16_0 : bandOK 16 0 = true := by decide +kernel
theorem pass_16_1 : bandOK 16 1 = true := by decide +kernel
theorem pass_16_2 : bandOK 16 2 = true := by decide +kernel
theorem pass_16_3 : bandOK 16 3 = true := by decide +kernel
theorem pass_16_4 : bandOK 16 4 = true := by decide +kernel
theorem pass_16_5 : bandOK 16 5 = true := by decide +kernel
theorem pass_16_6 : bandOK 16 6 = true := by decide +kernel
theorem pass_16_7 : bandOK 16 7 = true := by decide +kernel

theorem row_16 : ByRow 16 :=
  combine pass_16_0 pass_16_1 pass_16_2 pass_16_3 pass_16_4 pass_16_5 pass_16_6 pass_16_7

theorem pass_17_0 : bandOK 17 0 = true := by decide +kernel
theorem pass_17_1 : bandOK 17 1 = true := by decide +kernel
theorem pass_17_2 : bandOK 17 2 = true := by decide +kernel
theorem pass_17_3 : bandOK 17 3 = true := by decide +kernel
theorem pass_17_4 : bandOK 17 4 = true := by decide +kernel
theorem pass_17_5 : bandOK 17 5 = true := by decide +kernel
theorem pass_17_6 : bandOK 17 6 = true := by decide +kernel
theorem pass_17_7 : bandOK 17 7 = true := by decide +kernel

theorem row_17 : ByRow 17 :=
  combine pass_17_0 pass_17_1 pass_17_2 pass_17_3 pass_17_4 pass_17_5 pass_17_6 pass_17_7

theorem pass_18_0 : bandOK 18 0 = true := by decide +kernel
theorem pass_18_1 : bandOK 18 1 = true := by decide +kernel
theorem pass_18_2 : bandOK 18 2 = true := by decide +kernel
theorem pass_18_3 : bandOK 18 3 = true := by decide +kernel
theorem pass_18_4 : bandOK 18 4 = true := by decide +kernel
theorem pass_18_5 : bandOK 18 5 = true := by decide +kernel
theorem pass_18_6 : bandOK 18 6 = true := by decide +kernel
theorem pass_18_7 : bandOK 18 7 = true := by decide +kernel

theorem row_18 : ByRow 18 :=
  combine pass_18_0 pass_18_1 pass_18_2 pass_18_3 pass_18_4 pass_18_5 pass_18_6 pass_18_7

theorem pass_19_0 : bandOK 19 0 = true := by decide +kernel
theorem pass_19_1 : bandOK 19 1 = true := by decide +kernel
theorem pass_19_2 : bandOK 19 2 = true := by decide +kernel
theorem pass_19_3 : bandOK 19 3 = true := by decide +kernel
theorem pass_19_4 : bandOK 19 4 = true := by decide +kernel
theorem pass_19_5 : bandOK 19 5 = true := by decide +kernel
theorem pass_19_6 : bandOK 19 6 = true := by decide +kernel
theorem pass_19_7 : bandOK 19 7 = true := by decide +kernel

theorem row_19 : ByRow 19 :=
  combine pass_19_0 pass_19_1 pass_19_2 pass_19_3 pass_19_4 pass_19_5 pass_19_6 pass_19_7


#check row_16
#check row_17
#check row_18
#check row_19
#print axioms row_16
#print axioms row_17
#print axioms row_18
#print axioms row_19

end Binary73.F3T0
