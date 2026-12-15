import Binary73.F4Tiles92

namespace Binary73.F4T0

set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

theorem pass_58_0 : bandOK 58 0 = true := by decide +kernel
theorem pass_58_1 : bandOK 58 1 = true := by decide +kernel
theorem pass_58_2 : bandOK 58 2 = true := by decide +kernel
theorem pass_58_3 : bandOK 58 3 = true := by decide +kernel
theorem pass_58_4 : bandOK 58 4 = true := by decide +kernel
theorem pass_58_5 : bandOK 58 5 = true := by decide +kernel
theorem pass_58_6 : bandOK 58 6 = true := by decide +kernel
theorem pass_58_7 : bandOK 58 7 = true := by decide +kernel

theorem row_58 : ByRow 58 :=
  combine pass_58_0 pass_58_1 pass_58_2 pass_58_3 pass_58_4 pass_58_5 pass_58_6 pass_58_7

theorem pass_59_0 : bandOK 59 0 = true := by decide +kernel
theorem pass_59_1 : bandOK 59 1 = true := by decide +kernel
theorem pass_59_2 : bandOK 59 2 = true := by decide +kernel
theorem pass_59_3 : bandOK 59 3 = true := by decide +kernel
theorem pass_59_4 : bandOK 59 4 = true := by decide +kernel
theorem pass_59_5 : bandOK 59 5 = true := by decide +kernel
theorem pass_59_6 : bandOK 59 6 = true := by decide +kernel
theorem pass_59_7 : bandOK 59 7 = true := by decide +kernel

theorem row_59 : ByRow 59 :=
  combine pass_59_0 pass_59_1 pass_59_2 pass_59_3 pass_59_4 pass_59_5 pass_59_6 pass_59_7

theorem pass_62_0 : bandOK 62 0 = true := by decide +kernel
theorem pass_62_1 : bandOK 62 1 = true := by decide +kernel
theorem pass_62_2 : bandOK 62 2 = true := by decide +kernel
theorem pass_62_3 : bandOK 62 3 = true := by decide +kernel
theorem pass_62_4 : bandOK 62 4 = true := by decide +kernel
theorem pass_62_5 : bandOK 62 5 = true := by decide +kernel
theorem pass_62_6 : bandOK 62 6 = true := by decide +kernel
theorem pass_62_7 : bandOK 62 7 = true := by decide +kernel

theorem row_62 : ByRow 62 :=
  combine pass_62_0 pass_62_1 pass_62_2 pass_62_3 pass_62_4 pass_62_5 pass_62_6 pass_62_7

theorem pass_63_0 : bandOK 63 0 = true := by decide +kernel
theorem pass_63_1 : bandOK 63 1 = true := by decide +kernel
theorem pass_63_2 : bandOK 63 2 = true := by decide +kernel
theorem pass_63_3 : bandOK 63 3 = true := by decide +kernel
theorem pass_63_4 : bandOK 63 4 = true := by decide +kernel
theorem pass_63_5 : bandOK 63 5 = true := by decide +kernel
theorem pass_63_6 : bandOK 63 6 = true := by decide +kernel
theorem pass_63_7 : bandOK 63 7 = true := by decide +kernel

theorem row_63 : ByRow 63 :=
  combine pass_63_0 pass_63_1 pass_63_2 pass_63_3 pass_63_4 pass_63_5 pass_63_6 pass_63_7

theorem pass_66_0 : bandOK 66 0 = true := by decide +kernel
theorem pass_66_1 : bandOK 66 1 = true := by decide +kernel
theorem pass_66_2 : bandOK 66 2 = true := by decide +kernel
theorem pass_66_3 : bandOK 66 3 = true := by decide +kernel
theorem pass_66_4 : bandOK 66 4 = true := by decide +kernel
theorem pass_66_5 : bandOK 66 5 = true := by decide +kernel
theorem pass_66_6 : bandOK 66 6 = true := by decide +kernel
theorem pass_66_7 : bandOK 66 7 = true := by decide +kernel

theorem row_66 : ByRow 66 :=
  combine pass_66_0 pass_66_1 pass_66_2 pass_66_3 pass_66_4 pass_66_5 pass_66_6 pass_66_7

theorem pass_67_0 : bandOK 67 0 = true := by decide +kernel
theorem pass_67_1 : bandOK 67 1 = true := by decide +kernel
theorem pass_67_2 : bandOK 67 2 = true := by decide +kernel
theorem pass_67_3 : bandOK 67 3 = true := by decide +kernel
theorem pass_67_4 : bandOK 67 4 = true := by decide +kernel
theorem pass_67_5 : bandOK 67 5 = true := by decide +kernel
theorem pass_67_6 : bandOK 67 6 = true := by decide +kernel
theorem pass_67_7 : bandOK 67 7 = true := by decide +kernel

theorem row_67 : ByRow 67 :=
  combine pass_67_0 pass_67_1 pass_67_2 pass_67_3 pass_67_4 pass_67_5 pass_67_6 pass_67_7


#check row_58
#check row_59
#check row_62
#check row_63
#check row_66
#check row_67
#print axioms row_58
#print axioms row_59
#print axioms row_62
#print axioms row_63
#print axioms row_66
#print axioms row_67

end Binary73.F4T0
