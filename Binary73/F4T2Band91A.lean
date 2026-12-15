import Binary73.F4Initial91

namespace Binary73.F4T2

set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

theorem pass_0_0 : bandOK 0 0 = true := by decide +kernel

theorem pass_0_1 : bandOK 0 1 = true := by decide +kernel

theorem pass_0_2 : bandOK 0 2 = true := by decide +kernel

theorem pass_0_3 : bandOK 0 3 = true := by decide +kernel

theorem pass_0_4 : bandOK 0 4 = true := by decide +kernel

theorem pass_0_5 : bandOK 0 5 = true := by decide +kernel

theorem pass_0_6 : bandOK 0 6 = true := by decide +kernel

theorem pass_0_7 : bandOK 0 7 = true := by decide +kernel

theorem row_0 : ByRow 0 :=
  combine pass_0_0 pass_0_1 pass_0_2 pass_0_3 pass_0_4 pass_0_5 pass_0_6 pass_0_7

theorem pass_1_0 : bandOK 1 0 = true := by decide +kernel

theorem pass_1_1 : bandOK 1 1 = true := by decide +kernel

theorem pass_1_2 : bandOK 1 2 = true := by decide +kernel

theorem pass_1_3 : bandOK 1 3 = true := by decide +kernel

theorem pass_1_4 : bandOK 1 4 = true := by decide +kernel

theorem pass_1_5 : bandOK 1 5 = true := by decide +kernel

theorem pass_1_6 : bandOK 1 6 = true := by decide +kernel

theorem pass_1_7 : bandOK 1 7 = true := by decide +kernel

theorem row_1 : ByRow 1 :=
  combine pass_1_0 pass_1_1 pass_1_2 pass_1_3 pass_1_4 pass_1_5 pass_1_6 pass_1_7

theorem pass_2_0 : bandOK 2 0 = true := by decide +kernel

theorem pass_2_1 : bandOK 2 1 = true := by decide +kernel

theorem pass_2_2 : bandOK 2 2 = true := by decide +kernel

theorem pass_2_3 : bandOK 2 3 = true := by decide +kernel

theorem pass_2_4 : bandOK 2 4 = true := by decide +kernel

theorem pass_2_5 : bandOK 2 5 = true := by decide +kernel

theorem pass_2_6 : bandOK 2 6 = true := by decide +kernel

theorem pass_2_7 : bandOK 2 7 = true := by decide +kernel

theorem row_2 : ByRow 2 :=
  combine pass_2_0 pass_2_1 pass_2_2 pass_2_3 pass_2_4 pass_2_5 pass_2_6 pass_2_7

theorem pass_3_0 : bandOK 3 0 = true := by decide +kernel

theorem pass_3_1 : bandOK 3 1 = true := by decide +kernel

theorem pass_3_2 : bandOK 3 2 = true := by decide +kernel

theorem pass_3_3 : bandOK 3 3 = true := by decide +kernel

theorem pass_3_4 : bandOK 3 4 = true := by decide +kernel

theorem pass_3_5 : bandOK 3 5 = true := by decide +kernel

theorem pass_3_6 : bandOK 3 6 = true := by decide +kernel

theorem pass_3_7 : bandOK 3 7 = true := by decide +kernel

theorem row_3 : ByRow 3 :=
  combine pass_3_0 pass_3_1 pass_3_2 pass_3_3 pass_3_4 pass_3_5 pass_3_6 pass_3_7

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


#check row_0
#check row_1
#check row_2
#check row_3
#check row_8
#check row_9
#print axioms row_0
#print axioms row_1
#print axioms row_2
#print axioms row_3
#print axioms row_8
#print axioms row_9

end Binary73.F4T2
