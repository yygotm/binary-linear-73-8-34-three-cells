import Binary73.F4Join87

namespace Binary73.F4Heavy88
open F4Blocks84 F4Reps87 F4Join87

set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

/-- The eight consecutive windows in masksBC index order. -/
def bs (j : Fin 8) : List (Fin 32) :=
  (List.finRange 32).filter fun b => decide (b.val / 4 = j.val)

/-- Use exactly `F4Join87.strip`, including both exclusions in pendingD. -/
def window (r : Fin 140) (j : Fin 8) : List Address :=
  (bs j).flatMap (strip r)

theorem heavy_size : bs 1 = [4,5,6,7] ∧ (window 134 1).length = 128 := by
  decide +kernel

/-- This proof is reused for this window. -/
theorem heavy_ok : batchOK (window 134 1) = true := by
  decide +kernel

theorem heavy_clear : BlockClear (window 134 1) :=
  batch_sound heavy_ok

#check heavy_size
#check heavy_ok
#check heavy_clear
#print axioms heavy_size
#print axioms heavy_ok
#print axioms heavy_clear

end Binary73.F4Heavy88
