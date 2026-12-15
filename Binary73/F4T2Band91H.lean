import Binary73.F4Initial91

namespace Binary73.F4T2

set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

theorem pass_68_0 : bandOK 68 0 = true := by decide +kernel

theorem pass_68_1 : bandOK 68 1 = true := by decide +kernel

theorem pass_68_2 : bandOK 68 2 = true := by decide +kernel

theorem pass_68_3 : bandOK 68 3 = true := by decide +kernel

theorem pass_68_4 : bandOK 68 4 = true := by decide +kernel

theorem pass_68_5 : bandOK 68 5 = true := by decide +kernel

theorem pass_68_6 : bandOK 68 6 = true := by decide +kernel

theorem pass_68_7 : bandOK 68 7 = true := by decide +kernel

theorem row_68 : ByRow 68 :=
  combine pass_68_0 pass_68_1 pass_68_2 pass_68_3 pass_68_4 pass_68_5 pass_68_6 pass_68_7

theorem pass_69_0 : bandOK 69 0 = true := by decide +kernel

theorem pass_69_1 : bandOK 69 1 = true := by decide +kernel

theorem pass_69_2 : bandOK 69 2 = true := by decide +kernel

theorem pass_69_3 : bandOK 69 3 = true := by decide +kernel

theorem pass_69_4 : bandOK 69 4 = true := by decide +kernel

theorem pass_69_5 : bandOK 69 5 = true := by decide +kernel

theorem pass_69_6 : bandOK 69 6 = true := by decide +kernel

theorem pass_69_7 : bandOK 69 7 = true := by decide +kernel

theorem row_69 : ByRow 69 :=
  combine pass_69_0 pass_69_1 pass_69_2 pass_69_3 pass_69_4 pass_69_5 pass_69_6 pass_69_7


#check row_68
#check row_69
#print axioms row_68
#print axioms row_69

end Binary73.F4T2
