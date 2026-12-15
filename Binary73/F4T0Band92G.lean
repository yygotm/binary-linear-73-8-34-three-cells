import Binary73.F4Tiles92

namespace Binary73.F4T0

set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

theorem part_35_0_0 : tile 35 0 0 = true := by decide +kernel
theorem part_35_0_1 : tile 35 0 1 = true := by decide +kernel
theorem part_35_0_2 : tile 35 0 2 = true := by decide +kernel
theorem part_35_0_3 : tile 35 0 3 = true := by decide +kernel
theorem pass_35_0 : bandOK 35 0 = true := combine_tiles part_35_0_0 part_35_0_1 part_35_0_2 part_35_0_3
theorem part_35_1_0 : tile 35 1 0 = true := by decide +kernel
theorem part_35_1_1 : tile 35 1 1 = true := by decide +kernel
theorem part_35_1_2 : tile 35 1 2 = true := by decide +kernel
theorem part_35_1_3 : tile 35 1 3 = true := by decide +kernel
theorem pass_35_1 : bandOK 35 1 = true := combine_tiles part_35_1_0 part_35_1_1 part_35_1_2 part_35_1_3
theorem part_35_2_0 : tile 35 2 0 = true := by decide +kernel
theorem part_35_2_1 : tile 35 2 1 = true := by decide +kernel
theorem part_35_2_2 : tile 35 2 2 = true := by decide +kernel
theorem part_35_2_3 : tile 35 2 3 = true := by decide +kernel
theorem pass_35_2 : bandOK 35 2 = true := combine_tiles part_35_2_0 part_35_2_1 part_35_2_2 part_35_2_3
theorem part_35_3_0 : tile 35 3 0 = true := by decide +kernel
theorem part_35_3_1 : tile 35 3 1 = true := by decide +kernel
theorem part_35_3_2 : tile 35 3 2 = true := by decide +kernel
theorem part_35_3_3 : tile 35 3 3 = true := by decide +kernel
theorem pass_35_3 : bandOK 35 3 = true := combine_tiles part_35_3_0 part_35_3_1 part_35_3_2 part_35_3_3
theorem part_35_4_0 : tile 35 4 0 = true := by decide +kernel
theorem part_35_4_1 : tile 35 4 1 = true := by decide +kernel
theorem part_35_4_2 : tile 35 4 2 = true := by decide +kernel
theorem part_35_4_3 : tile 35 4 3 = true := by decide +kernel
theorem pass_35_4 : bandOK 35 4 = true := combine_tiles part_35_4_0 part_35_4_1 part_35_4_2 part_35_4_3
theorem part_35_5_0 : tile 35 5 0 = true := by decide +kernel
theorem part_35_5_1 : tile 35 5 1 = true := by decide +kernel
theorem part_35_5_2 : tile 35 5 2 = true := by decide +kernel
theorem part_35_5_3 : tile 35 5 3 = true := by decide +kernel
theorem pass_35_5 : bandOK 35 5 = true := combine_tiles part_35_5_0 part_35_5_1 part_35_5_2 part_35_5_3
theorem part_35_6_0 : tile 35 6 0 = true := by decide +kernel
theorem part_35_6_1 : tile 35 6 1 = true := by decide +kernel
theorem part_35_6_2 : tile 35 6 2 = true := by decide +kernel
theorem part_35_6_3 : tile 35 6 3 = true := by decide +kernel
theorem pass_35_6 : bandOK 35 6 = true := combine_tiles part_35_6_0 part_35_6_1 part_35_6_2 part_35_6_3
theorem part_35_7_0 : tile 35 7 0 = true := by decide +kernel
theorem part_35_7_1 : tile 35 7 1 = true := by decide +kernel
theorem part_35_7_2 : tile 35 7 2 = true := by decide +kernel
theorem part_35_7_3 : tile 35 7 3 = true := by decide +kernel
theorem pass_35_7 : bandOK 35 7 = true := combine_tiles part_35_7_0 part_35_7_1 part_35_7_2 part_35_7_3

theorem row_35 : ByRow 35 :=
  combine pass_35_0 pass_35_1 pass_35_2 pass_35_3 pass_35_4 pass_35_5 pass_35_6 pass_35_7


#check row_35
#print axioms row_35

end Binary73.F4T0
