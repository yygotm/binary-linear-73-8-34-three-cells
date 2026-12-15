import Binary73.F4Tiles92

namespace Binary73.F4T0

set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

theorem pass_24_0 : bandOK 24 0 = true := by decide +kernel
theorem pass_24_1 : bandOK 24 1 = true := by decide +kernel
theorem pass_24_2 : bandOK 24 2 = true := by decide +kernel
theorem pass_24_3 : bandOK 24 3 = true := by decide +kernel
theorem pass_24_4 : bandOK 24 4 = true := by decide +kernel
theorem pass_24_5 : bandOK 24 5 = true := by decide +kernel
theorem pass_24_6 : bandOK 24 6 = true := by decide +kernel
theorem pass_24_7 : bandOK 24 7 = true := by decide +kernel

theorem row_24 : ByRow 24 :=
  combine pass_24_0 pass_24_1 pass_24_2 pass_24_3 pass_24_4 pass_24_5 pass_24_6 pass_24_7

theorem pass_25_0 : bandOK 25 0 = true := by decide +kernel
theorem pass_25_1 : bandOK 25 1 = true := by decide +kernel
theorem pass_25_2 : bandOK 25 2 = true := by decide +kernel
theorem pass_25_3 : bandOK 25 3 = true := by decide +kernel
theorem pass_25_4 : bandOK 25 4 = true := by decide +kernel
theorem pass_25_5 : bandOK 25 5 = true := by decide +kernel
theorem pass_25_6 : bandOK 25 6 = true := by decide +kernel
theorem pass_25_7 : bandOK 25 7 = true := by decide +kernel

theorem row_25 : ByRow 25 :=
  combine pass_25_0 pass_25_1 pass_25_2 pass_25_3 pass_25_4 pass_25_5 pass_25_6 pass_25_7

theorem pass_26_0 : bandOK 26 0 = true := by decide +kernel
theorem pass_26_1 : bandOK 26 1 = true := by decide +kernel
theorem pass_26_2 : bandOK 26 2 = true := by decide +kernel
theorem pass_26_3 : bandOK 26 3 = true := by decide +kernel
theorem pass_26_4 : bandOK 26 4 = true := by decide +kernel
theorem pass_26_5 : bandOK 26 5 = true := by decide +kernel
theorem pass_26_6 : bandOK 26 6 = true := by decide +kernel
theorem pass_26_7 : bandOK 26 7 = true := by decide +kernel

theorem row_26 : ByRow 26 :=
  combine pass_26_0 pass_26_1 pass_26_2 pass_26_3 pass_26_4 pass_26_5 pass_26_6 pass_26_7

theorem pass_27_0 : bandOK 27 0 = true := by decide +kernel
theorem pass_27_1 : bandOK 27 1 = true := by decide +kernel
theorem pass_27_2 : bandOK 27 2 = true := by decide +kernel
theorem pass_27_3 : bandOK 27 3 = true := by decide +kernel
theorem pass_27_4 : bandOK 27 4 = true := by decide +kernel
theorem pass_27_5 : bandOK 27 5 = true := by decide +kernel
theorem pass_27_6 : bandOK 27 6 = true := by decide +kernel
theorem pass_27_7 : bandOK 27 7 = true := by decide +kernel

theorem row_27 : ByRow 27 :=
  combine pass_27_0 pass_27_1 pass_27_2 pass_27_3 pass_27_4 pass_27_5 pass_27_6 pass_27_7


#check row_24
#check row_25
#check row_26
#check row_27
#print axioms row_24
#print axioms row_25
#print axioms row_26
#print axioms row_27

end Binary73.F4T0
