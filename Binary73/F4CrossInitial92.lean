import Binary73.F4Tiles92

namespace Binary73.F4T0

set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

theorem part_30_3_0 : tile 30 3 0 = true := by decide +kernel
theorem part_30_3_1 : tile 30 3 1 = true := by decide +kernel
theorem part_30_3_2 : tile 30 3 2 = true := by decide +kernel
theorem part_30_3_3 : tile 30 3 3 = true := by decide +kernel
theorem pass_30_3 : bandOK 30 3 = true := combine_tiles part_30_3_0 part_30_3_1 part_30_3_2 part_30_3_3

#check pass_30_3
#print axioms pass_30_3

end Binary73.F4T0
