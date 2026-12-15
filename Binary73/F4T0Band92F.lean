import Binary73.F4Tiles92
import Binary73.F4Dense92

namespace Binary73.F4T0

set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

theorem part_34_0_0 : tile 34 0 0 = true := by decide +kernel
theorem part_34_0_1 : tile 34 0 1 = true := by decide +kernel
theorem part_34_0_2 : tile 34 0 2 = true := by decide +kernel
theorem part_34_0_3 : tile 34 0 3 = true := by decide +kernel
theorem pass_34_0 : bandOK 34 0 = true := combine_tiles part_34_0_0 part_34_0_1 part_34_0_2 part_34_0_3
theorem part_34_1_0 : tile 34 1 0 = true := by decide +kernel
theorem part_34_1_1 : tile 34 1 1 = true := by decide +kernel
theorem part_34_1_2 : tile 34 1 2 = true := by decide +kernel
theorem part_34_1_3 : tile 34 1 3 = true := by decide +kernel
theorem pass_34_1 : bandOK 34 1 = true := combine_tiles part_34_1_0 part_34_1_1 part_34_1_2 part_34_1_3
theorem part_34_3_0 : tile 34 3 0 = true := by decide +kernel
theorem part_34_3_1 : tile 34 3 1 = true := by decide +kernel
theorem part_34_3_2 : tile 34 3 2 = true := by decide +kernel
theorem part_34_3_3 : tile 34 3 3 = true := by decide +kernel
theorem pass_34_3 : bandOK 34 3 = true := combine_tiles part_34_3_0 part_34_3_1 part_34_3_2 part_34_3_3
theorem part_34_4_0 : tile 34 4 0 = true := by decide +kernel
theorem part_34_4_1 : tile 34 4 1 = true := by decide +kernel
theorem part_34_4_2 : tile 34 4 2 = true := by decide +kernel
theorem part_34_4_3 : tile 34 4 3 = true := by decide +kernel
theorem pass_34_4 : bandOK 34 4 = true := combine_tiles part_34_4_0 part_34_4_1 part_34_4_2 part_34_4_3
theorem part_34_5_0 : tile 34 5 0 = true := by decide +kernel
theorem part_34_5_1 : tile 34 5 1 = true := by decide +kernel
theorem part_34_5_2 : tile 34 5 2 = true := by decide +kernel
theorem part_34_5_3 : tile 34 5 3 = true := by decide +kernel
theorem pass_34_5 : bandOK 34 5 = true := combine_tiles part_34_5_0 part_34_5_1 part_34_5_2 part_34_5_3
theorem part_34_6_0 : tile 34 6 0 = true := by decide +kernel
theorem part_34_6_1 : tile 34 6 1 = true := by decide +kernel
theorem part_34_6_2 : tile 34 6 2 = true := by decide +kernel
theorem part_34_6_3 : tile 34 6 3 = true := by decide +kernel
theorem pass_34_6 : bandOK 34 6 = true := combine_tiles part_34_6_0 part_34_6_1 part_34_6_2 part_34_6_3
theorem part_34_7_0 : tile 34 7 0 = true := by decide +kernel
theorem part_34_7_1 : tile 34 7 1 = true := by decide +kernel
theorem part_34_7_2 : tile 34 7 2 = true := by decide +kernel
theorem part_34_7_3 : tile 34 7 3 = true := by decide +kernel
theorem pass_34_7 : bandOK 34 7 = true := combine_tiles part_34_7_0 part_34_7_1 part_34_7_2 part_34_7_3

theorem row_34 : ByRow 34 :=
  combine pass_34_0 pass_34_1 pass_34_2 pass_34_3 pass_34_4 pass_34_5 pass_34_6 pass_34_7


#check row_34
#print axioms row_34

end Binary73.F4T0
