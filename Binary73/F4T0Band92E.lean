import Binary73.F4Tiles92

namespace Binary73.F4T0

set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

theorem part_31_0_0 : tile 31 0 0 = true := by decide +kernel
theorem part_31_0_1 : tile 31 0 1 = true := by decide +kernel
theorem part_31_0_2 : tile 31 0 2 = true := by decide +kernel
theorem part_31_0_3 : tile 31 0 3 = true := by decide +kernel
theorem pass_31_0 : bandOK 31 0 = true := combine_tiles part_31_0_0 part_31_0_1 part_31_0_2 part_31_0_3
theorem part_31_1_0 : tile 31 1 0 = true := by decide +kernel
theorem part_31_1_1 : tile 31 1 1 = true := by decide +kernel
theorem part_31_1_2 : tile 31 1 2 = true := by decide +kernel
theorem part_31_1_3 : tile 31 1 3 = true := by decide +kernel
theorem pass_31_1 : bandOK 31 1 = true := combine_tiles part_31_1_0 part_31_1_1 part_31_1_2 part_31_1_3
theorem part_31_2_0 : tile 31 2 0 = true := by decide +kernel
theorem part_31_2_1 : tile 31 2 1 = true := by decide +kernel
theorem part_31_2_2 : tile 31 2 2 = true := by decide +kernel
theorem part_31_2_3 : tile 31 2 3 = true := by decide +kernel
theorem pass_31_2 : bandOK 31 2 = true := combine_tiles part_31_2_0 part_31_2_1 part_31_2_2 part_31_2_3
theorem part_31_3_0 : tile 31 3 0 = true := by decide +kernel
theorem part_31_3_1 : tile 31 3 1 = true := by decide +kernel
theorem part_31_3_2 : tile 31 3 2 = true := by decide +kernel
theorem part_31_3_3 : tile 31 3 3 = true := by decide +kernel
theorem pass_31_3 : bandOK 31 3 = true := combine_tiles part_31_3_0 part_31_3_1 part_31_3_2 part_31_3_3
theorem part_31_4_0 : tile 31 4 0 = true := by decide +kernel
theorem part_31_4_1 : tile 31 4 1 = true := by decide +kernel
theorem part_31_4_2 : tile 31 4 2 = true := by decide +kernel
theorem part_31_4_3 : tile 31 4 3 = true := by decide +kernel
theorem pass_31_4 : bandOK 31 4 = true := combine_tiles part_31_4_0 part_31_4_1 part_31_4_2 part_31_4_3
theorem part_31_5_0 : tile 31 5 0 = true := by decide +kernel
theorem part_31_5_1 : tile 31 5 1 = true := by decide +kernel
theorem part_31_5_2 : tile 31 5 2 = true := by decide +kernel
theorem part_31_5_3 : tile 31 5 3 = true := by decide +kernel
theorem pass_31_5 : bandOK 31 5 = true := combine_tiles part_31_5_0 part_31_5_1 part_31_5_2 part_31_5_3
theorem part_31_6_0 : tile 31 6 0 = true := by decide +kernel
theorem part_31_6_1 : tile 31 6 1 = true := by decide +kernel
theorem part_31_6_2 : tile 31 6 2 = true := by decide +kernel
theorem part_31_6_3 : tile 31 6 3 = true := by decide +kernel
theorem pass_31_6 : bandOK 31 6 = true := combine_tiles part_31_6_0 part_31_6_1 part_31_6_2 part_31_6_3
theorem part_31_7_0 : tile 31 7 0 = true := by decide +kernel
theorem part_31_7_1 : tile 31 7 1 = true := by decide +kernel
theorem part_31_7_2 : tile 31 7 2 = true := by decide +kernel
theorem part_31_7_3 : tile 31 7 3 = true := by decide +kernel
theorem pass_31_7 : bandOK 31 7 = true := combine_tiles part_31_7_0 part_31_7_1 part_31_7_2 part_31_7_3

theorem row_31 : ByRow 31 :=
  combine pass_31_0 pass_31_1 pass_31_2 pass_31_3 pass_31_4 pass_31_5 pass_31_6 pass_31_7


#check row_31
#print axioms row_31

end Binary73.F4T0
