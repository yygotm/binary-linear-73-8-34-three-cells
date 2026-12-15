import Binary73.F4Tiles92

namespace Binary73.F4T0

set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

theorem part_34_2_0 : tile 34 2 0 = true := by decide +kernel
theorem part_34_2_1 : tile 34 2 1 = true := by decide +kernel
theorem part_34_2_2 : tile 34 2 2 = true := by decide +kernel
theorem part_34_2_3 : tile 34 2 3 = true := by decide +kernel
theorem pass_34_2 : bandOK 34 2 = true := combine_tiles part_34_2_0 part_34_2_1 part_34_2_2 part_34_2_3

#check pass_34_2
#print axioms pass_34_2

end Binary73.F4T0
