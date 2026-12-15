import Binary73.F3Bands96

namespace Binary73.F3T2

set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

theorem pass_12_0 : bandOK 12 0 = true := by decide +kernel
theorem pass_12_1 : bandOK 12 1 = true := by decide +kernel
theorem pass_12_2 : bandOK 12 2 = true := by decide +kernel
theorem pass_12_3 : bandOK 12 3 = true := by decide +kernel
theorem pass_12_4 : bandOK 12 4 = true := by decide +kernel
theorem pass_12_5 : bandOK 12 5 = true := by decide +kernel
theorem pass_12_6 : bandOK 12 6 = true := by decide +kernel
theorem pass_12_7 : bandOK 12 7 = true := by decide +kernel

theorem row_12 : ByRow 12 :=
  combine pass_12_0 pass_12_1 pass_12_2 pass_12_3 pass_12_4 pass_12_5 pass_12_6 pass_12_7

theorem pass_13_0 : bandOK 13 0 = true := by decide +kernel
theorem pass_13_1 : bandOK 13 1 = true := by decide +kernel
theorem pass_13_2 : bandOK 13 2 = true := by decide +kernel
theorem pass_13_3 : bandOK 13 3 = true := by decide +kernel
theorem pass_13_4 : bandOK 13 4 = true := by decide +kernel
theorem pass_13_5 : bandOK 13 5 = true := by decide +kernel
theorem pass_13_6 : bandOK 13 6 = true := by decide +kernel
theorem pass_13_7 : bandOK 13 7 = true := by decide +kernel

theorem row_13 : ByRow 13 :=
  combine pass_13_0 pass_13_1 pass_13_2 pass_13_3 pass_13_4 pass_13_5 pass_13_6 pass_13_7

theorem pass_14_0 : bandOK 14 0 = true := by decide +kernel
theorem pass_14_1 : bandOK 14 1 = true := by decide +kernel
theorem pass_14_2 : bandOK 14 2 = true := by decide +kernel
theorem pass_14_3 : bandOK 14 3 = true := by decide +kernel
theorem pass_14_4 : bandOK 14 4 = true := by decide +kernel
theorem pass_14_5 : bandOK 14 5 = true := by decide +kernel
theorem pass_14_6 : bandOK 14 6 = true := by decide +kernel
theorem pass_14_7 : bandOK 14 7 = true := by decide +kernel

theorem row_14 : ByRow 14 :=
  combine pass_14_0 pass_14_1 pass_14_2 pass_14_3 pass_14_4 pass_14_5 pass_14_6 pass_14_7

theorem pass_15_0 : bandOK 15 0 = true := by decide +kernel
theorem pass_15_1 : bandOK 15 1 = true := by decide +kernel
theorem pass_15_2 : bandOK 15 2 = true := by decide +kernel
theorem pass_15_3 : bandOK 15 3 = true := by decide +kernel
theorem pass_15_4 : bandOK 15 4 = true := by decide +kernel
theorem pass_15_5 : bandOK 15 5 = true := by decide +kernel
theorem pass_15_6 : bandOK 15 6 = true := by decide +kernel
theorem pass_15_7 : bandOK 15 7 = true := by decide +kernel

theorem row_15 : ByRow 15 :=
  combine pass_15_0 pass_15_1 pass_15_2 pass_15_3 pass_15_4 pass_15_5 pass_15_6 pass_15_7


#check row_12
#check row_13
#check row_14
#check row_15
#print axioms row_12
#print axioms row_13
#print axioms row_14
#print axioms row_15

end Binary73.F3T2
