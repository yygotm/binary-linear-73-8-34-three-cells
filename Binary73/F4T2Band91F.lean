import Binary73.F4Initial91

namespace Binary73.F4T2

set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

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


#check row_62
#check row_63
#print axioms row_62
#print axioms row_63

end Binary73.F4T2
