import Binary73.F4Heavy88

namespace Binary73.F4Dense88
open F4Blocks84 F4Reps87 F4Heavy88

set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

/-- Window selected for the large number of count vectors.
    The same window is used for row 59. -/
theorem dense_size : bs 1 = [4,5,6,7] ∧ (window 59 1).length = 128 := by
  decide +kernel

theorem dense_ok : batchOK (window 59 1) = true := by
  decide +kernel

theorem dense_clear : BlockClear (window 59 1) := batch_sound dense_ok

#check dense_size
#check dense_ok
#check dense_clear
#print axioms dense_size
#print axioms dense_ok
#print axioms dense_clear

end Binary73.F4Dense88
