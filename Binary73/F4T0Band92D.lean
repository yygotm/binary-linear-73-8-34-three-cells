import Binary73.F4Tiles92
import Binary73.F4CrossInitial92

namespace Binary73.F4T0

set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

theorem part_30_0_0 : tile 30 0 0 = true := by decide +kernel
theorem part_30_0_1 : tile 30 0 1 = true := by decide +kernel
theorem part_30_0_2 : tile 30 0 2 = true := by decide +kernel
theorem part_30_0_3 : tile 30 0 3 = true := by decide +kernel
theorem pass_30_0 : bandOK 30 0 = true := combine_tiles part_30_0_0 part_30_0_1 part_30_0_2 part_30_0_3
theorem part_30_1_0 : tile 30 1 0 = true := by decide +kernel
theorem part_30_1_1 : tile 30 1 1 = true := by decide +kernel
theorem part_30_1_2 : tile 30 1 2 = true := by decide +kernel
theorem part_30_1_3 : tile 30 1 3 = true := by decide +kernel
theorem pass_30_1 : bandOK 30 1 = true := combine_tiles part_30_1_0 part_30_1_1 part_30_1_2 part_30_1_3
theorem part_30_2_0 : tile 30 2 0 = true := by decide +kernel
theorem part_30_2_1 : tile 30 2 1 = true := by decide +kernel
theorem part_30_2_2 : tile 30 2 2 = true := by decide +kernel
theorem part_30_2_3 : tile 30 2 3 = true := by decide +kernel
theorem pass_30_2 : bandOK 30 2 = true := combine_tiles part_30_2_0 part_30_2_1 part_30_2_2 part_30_2_3
theorem part_30_4_0 : tile 30 4 0 = true := by decide +kernel
theorem part_30_4_1 : tile 30 4 1 = true := by decide +kernel
theorem part_30_4_2 : tile 30 4 2 = true := by decide +kernel
theorem part_30_4_3 : tile 30 4 3 = true := by decide +kernel
theorem pass_30_4 : bandOK 30 4 = true := combine_tiles part_30_4_0 part_30_4_1 part_30_4_2 part_30_4_3
theorem part_30_5_0 : tile 30 5 0 = true := by decide +kernel
theorem part_30_5_1 : tile 30 5 1 = true := by decide +kernel
theorem part_30_5_2 : tile 30 5 2 = true := by decide +kernel
theorem part_30_5_3 : tile 30 5 3 = true := by decide +kernel
theorem pass_30_5 : bandOK 30 5 = true := combine_tiles part_30_5_0 part_30_5_1 part_30_5_2 part_30_5_3
theorem part_30_6_0 : tile 30 6 0 = true := by decide +kernel
theorem part_30_6_1 : tile 30 6 1 = true := by decide +kernel
theorem part_30_6_2 : tile 30 6 2 = true := by decide +kernel
theorem part_30_6_3 : tile 30 6 3 = true := by decide +kernel
theorem pass_30_6 : bandOK 30 6 = true := combine_tiles part_30_6_0 part_30_6_1 part_30_6_2 part_30_6_3
theorem part_30_7_0 : tile 30 7 0 = true := by decide +kernel
theorem part_30_7_1 : tile 30 7 1 = true := by decide +kernel
theorem part_30_7_2 : tile 30 7 2 = true := by decide +kernel
theorem part_30_7_3 : tile 30 7 3 = true := by decide +kernel
theorem pass_30_7 : bandOK 30 7 = true := combine_tiles part_30_7_0 part_30_7_1 part_30_7_2 part_30_7_3

theorem row_30 : ByRow 30 :=
  combine pass_30_0 pass_30_1 pass_30_2 pass_30_3 pass_30_4 pass_30_5 pass_30_6 pass_30_7


#check row_30
#print axioms row_30

end Binary73.F4T0
