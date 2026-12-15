import Binary73.F4Initial91

namespace Binary73.F4T2

set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

theorem pass_70_0 : bandOK 70 0 = true := by decide +kernel

theorem pass_70_1 : bandOK 70 1 = true := by decide +kernel

theorem pass_70_2 : bandOK 70 2 = true := by decide +kernel

theorem pass_70_3 : bandOK 70 3 = true := by decide +kernel

theorem pass_70_4 : bandOK 70 4 = true := by decide +kernel

theorem pass_70_5 : bandOK 70 5 = true := by decide +kernel

theorem pass_70_6 : bandOK 70 6 = true := by decide +kernel

theorem pass_70_7 : bandOK 70 7 = true := by decide +kernel

theorem row_70 : ByRow 70 :=
  combine pass_70_0 pass_70_1 pass_70_2 pass_70_3 pass_70_4 pass_70_5 pass_70_6 pass_70_7


#check row_70
#print axioms row_70

end Binary73.F4T2
