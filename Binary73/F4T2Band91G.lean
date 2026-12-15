import Binary73.F4Initial91

namespace Binary73.F4T2

set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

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


#check row_66
#check row_67
#print axioms row_66
#print axioms row_67

end Binary73.F4T2
