import Binary73.F3Bands95

namespace Binary73.F3T3

set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

theorem pass_8_0 : bandOK 8 0 = true := by decide +kernel
theorem pass_8_1 : bandOK 8 1 = true := by decide +kernel
theorem pass_8_2 : bandOK 8 2 = true := by decide +kernel
theorem pass_8_3 : bandOK 8 3 = true := by decide +kernel
theorem pass_8_4 : bandOK 8 4 = true := by decide +kernel
theorem pass_8_5 : bandOK 8 5 = true := by decide +kernel
theorem pass_8_6 : bandOK 8 6 = true := by decide +kernel
theorem pass_8_7 : bandOK 8 7 = true := by decide +kernel

theorem row_8 : ByRow 8 :=
  combine pass_8_0 pass_8_1 pass_8_2 pass_8_3 pass_8_4 pass_8_5 pass_8_6 pass_8_7

theorem pass_9_0 : bandOK 9 0 = true := by decide +kernel
theorem pass_9_1 : bandOK 9 1 = true := by decide +kernel
theorem pass_9_2 : bandOK 9 2 = true := by decide +kernel
theorem pass_9_3 : bandOK 9 3 = true := by decide +kernel
theorem pass_9_4 : bandOK 9 4 = true := by decide +kernel
theorem pass_9_5 : bandOK 9 5 = true := by decide +kernel
theorem pass_9_6 : bandOK 9 6 = true := by decide +kernel
theorem pass_9_7 : bandOK 9 7 = true := by decide +kernel

theorem row_9 : ByRow 9 :=
  combine pass_9_0 pass_9_1 pass_9_2 pass_9_3 pass_9_4 pass_9_5 pass_9_6 pass_9_7

theorem pass_10_0 : bandOK 10 0 = true := by decide +kernel
theorem pass_10_1 : bandOK 10 1 = true := by decide +kernel
theorem pass_10_2 : bandOK 10 2 = true := by decide +kernel
theorem pass_10_3 : bandOK 10 3 = true := by decide +kernel
theorem pass_10_4 : bandOK 10 4 = true := by decide +kernel
theorem pass_10_5 : bandOK 10 5 = true := by decide +kernel
theorem pass_10_6 : bandOK 10 6 = true := by decide +kernel
theorem pass_10_7 : bandOK 10 7 = true := by decide +kernel

theorem row_10 : ByRow 10 :=
  combine pass_10_0 pass_10_1 pass_10_2 pass_10_3 pass_10_4 pass_10_5 pass_10_6 pass_10_7

theorem pass_11_0 : bandOK 11 0 = true := by decide +kernel
theorem pass_11_1 : bandOK 11 1 = true := by decide +kernel
theorem pass_11_2 : bandOK 11 2 = true := by decide +kernel
theorem pass_11_3 : bandOK 11 3 = true := by decide +kernel
theorem pass_11_4 : bandOK 11 4 = true := by decide +kernel
theorem pass_11_5 : bandOK 11 5 = true := by decide +kernel
theorem pass_11_6 : bandOK 11 6 = true := by decide +kernel
theorem pass_11_7 : bandOK 11 7 = true := by decide +kernel

theorem row_11 : ByRow 11 :=
  combine pass_11_0 pass_11_1 pass_11_2 pass_11_3 pass_11_4 pass_11_5 pass_11_6 pass_11_7


#check row_8
#check row_9
#check row_10
#check row_11
#print axioms row_8
#print axioms row_9
#print axioms row_10
#print axioms row_11

end Binary73.F3T3
