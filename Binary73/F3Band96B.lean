import Binary73.F3Light96

namespace Binary73.F3T2

set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

theorem pass_4_1 : bandOK 4 1 = true := by decide +kernel
theorem pass_4_2 : bandOK 4 2 = true := by decide +kernel
theorem pass_4_3 : bandOK 4 3 = true := by decide +kernel
theorem pass_4_4 : bandOK 4 4 = true := by decide +kernel
theorem pass_4_5 : bandOK 4 5 = true := by decide +kernel
theorem pass_4_6 : bandOK 4 6 = true := by decide +kernel
theorem pass_4_7 : bandOK 4 7 = true := by decide +kernel

theorem row_4 : ByRow 4 :=
  combine pass_4_0 pass_4_1 pass_4_2 pass_4_3 pass_4_4 pass_4_5 pass_4_6 pass_4_7

theorem pass_5_0 : bandOK 5 0 = true := by decide +kernel
theorem pass_5_1 : bandOK 5 1 = true := by decide +kernel
theorem pass_5_2 : bandOK 5 2 = true := by decide +kernel
theorem pass_5_3 : bandOK 5 3 = true := by decide +kernel
theorem pass_5_4 : bandOK 5 4 = true := by decide +kernel
theorem pass_5_5 : bandOK 5 5 = true := by decide +kernel
theorem pass_5_6 : bandOK 5 6 = true := by decide +kernel
theorem pass_5_7 : bandOK 5 7 = true := by decide +kernel

theorem row_5 : ByRow 5 :=
  combine pass_5_0 pass_5_1 pass_5_2 pass_5_3 pass_5_4 pass_5_5 pass_5_6 pass_5_7

theorem pass_6_0 : bandOK 6 0 = true := by decide +kernel
theorem pass_6_1 : bandOK 6 1 = true := by decide +kernel
theorem pass_6_2 : bandOK 6 2 = true := by decide +kernel
theorem pass_6_3 : bandOK 6 3 = true := by decide +kernel
theorem pass_6_4 : bandOK 6 4 = true := by decide +kernel
theorem pass_6_5 : bandOK 6 5 = true := by decide +kernel
theorem pass_6_6 : bandOK 6 6 = true := by decide +kernel
theorem pass_6_7 : bandOK 6 7 = true := by decide +kernel

theorem row_6 : ByRow 6 :=
  combine pass_6_0 pass_6_1 pass_6_2 pass_6_3 pass_6_4 pass_6_5 pass_6_6 pass_6_7

theorem pass_7_0 : bandOK 7 0 = true := by decide +kernel
theorem pass_7_1 : bandOK 7 1 = true := by decide +kernel
theorem pass_7_2 : bandOK 7 2 = true := by decide +kernel
theorem pass_7_3 : bandOK 7 3 = true := by decide +kernel
theorem pass_7_4 : bandOK 7 4 = true := by decide +kernel
theorem pass_7_5 : bandOK 7 5 = true := by decide +kernel
theorem pass_7_6 : bandOK 7 6 = true := by decide +kernel
theorem pass_7_7 : bandOK 7 7 = true := by decide +kernel

theorem row_7 : ByRow 7 :=
  combine pass_7_0 pass_7_1 pass_7_2 pass_7_3 pass_7_4 pass_7_5 pass_7_6 pass_7_7


#check row_4
#check row_5
#check row_6
#check row_7
#print axioms row_4
#print axioms row_5
#print axioms row_6
#print axioms row_7

end Binary73.F3T2
