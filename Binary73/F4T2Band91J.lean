import Binary73.F4Initial91

namespace Binary73.F4T2

set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

theorem pass_71_0 : bandOK 71 0 = true := by decide +kernel

theorem pass_71_1 : bandOK 71 1 = true := by decide +kernel

theorem pass_71_2 : bandOK 71 2 = true := by decide +kernel

theorem pass_71_3 : bandOK 71 3 = true := by decide +kernel

theorem pass_71_4 : bandOK 71 4 = true := by decide +kernel

theorem pass_71_5 : bandOK 71 5 = true := by decide +kernel

theorem pass_71_6 : bandOK 71 6 = true := by decide +kernel

theorem pass_71_7 : bandOK 71 7 = true := by decide +kernel

theorem row_71 : ByRow 71 :=
  combine pass_71_0 pass_71_1 pass_71_2 pass_71_3 pass_71_4 pass_71_5 pass_71_6 pass_71_7


#check row_71
#print axioms row_71

end Binary73.F4T2
