import Binary73.F4Initial91

namespace Binary73.F4T2

set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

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

theorem pass_20_0 : bandOK 20 0 = true := by decide +kernel

theorem pass_20_1 : bandOK 20 1 = true := by decide +kernel

theorem pass_20_2 : bandOK 20 2 = true := by decide +kernel

theorem pass_20_3 : bandOK 20 3 = true := by decide +kernel

theorem pass_20_4 : bandOK 20 4 = true := by decide +kernel

theorem pass_20_5 : bandOK 20 5 = true := by decide +kernel

theorem pass_20_6 : bandOK 20 6 = true := by decide +kernel

theorem pass_20_7 : bandOK 20 7 = true := by decide +kernel

theorem row_20 : ByRow 20 :=
  combine pass_20_0 pass_20_1 pass_20_2 pass_20_3 pass_20_4 pass_20_5 pass_20_6 pass_20_7

theorem pass_21_0 : bandOK 21 0 = true := by decide +kernel

theorem pass_21_1 : bandOK 21 1 = true := by decide +kernel

theorem pass_21_2 : bandOK 21 2 = true := by decide +kernel

theorem pass_21_3 : bandOK 21 3 = true := by decide +kernel

theorem pass_21_4 : bandOK 21 4 = true := by decide +kernel

theorem pass_21_5 : bandOK 21 5 = true := by decide +kernel

theorem pass_21_6 : bandOK 21 6 = true := by decide +kernel

theorem pass_21_7 : bandOK 21 7 = true := by decide +kernel

theorem row_21 : ByRow 21 :=
  combine pass_21_0 pass_21_1 pass_21_2 pass_21_3 pass_21_4 pass_21_5 pass_21_6 pass_21_7

theorem pass_22_0 : bandOK 22 0 = true := by decide +kernel

theorem pass_22_1 : bandOK 22 1 = true := by decide +kernel

theorem pass_22_2 : bandOK 22 2 = true := by decide +kernel

theorem pass_22_3 : bandOK 22 3 = true := by decide +kernel

theorem pass_22_4 : bandOK 22 4 = true := by decide +kernel

theorem pass_22_5 : bandOK 22 5 = true := by decide +kernel

theorem pass_22_6 : bandOK 22 6 = true := by decide +kernel

theorem pass_22_7 : bandOK 22 7 = true := by decide +kernel

theorem row_22 : ByRow 22 :=
  combine pass_22_0 pass_22_1 pass_22_2 pass_22_3 pass_22_4 pass_22_5 pass_22_6 pass_22_7

theorem pass_23_0 : bandOK 23 0 = true := by decide +kernel

theorem pass_23_1 : bandOK 23 1 = true := by decide +kernel

theorem pass_23_2 : bandOK 23 2 = true := by decide +kernel

theorem pass_23_3 : bandOK 23 3 = true := by decide +kernel

theorem pass_23_4 : bandOK 23 4 = true := by decide +kernel

theorem pass_23_5 : bandOK 23 5 = true := by decide +kernel

theorem pass_23_6 : bandOK 23 6 = true := by decide +kernel

theorem pass_23_7 : bandOK 23 7 = true := by decide +kernel

theorem row_23 : ByRow 23 :=
  combine pass_23_0 pass_23_1 pass_23_2 pass_23_3 pass_23_4 pass_23_5 pass_23_6 pass_23_7


#check row_10
#check row_11
#check row_20
#check row_21
#check row_22
#check row_23
#print axioms row_10
#print axioms row_11
#print axioms row_20
#print axioms row_21
#print axioms row_22
#print axioms row_23

end Binary73.F4T2
