import Binary73.F4Gate86

namespace Binary73.F4Gate86D
open F4Gate86

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

/-- Only the f rows 105 through 139 (inclusive). No mask loop. -/
theorem verified : checkBand 3 = true := by
  decide +kernel

theorem band_exact {r : Fin 140} (hr : r ∈ band 3) : actual r = table r :=
  checked_at verified hr

theorem band_size : (band 3).length = 35 ∧
    ((band 3).filter (fun r => decide (table r = .noCounts))) = [105,108,109,112,113,114,115,116,117,120,121,124,125,128,129,132,133,136,137] ∧
    ((band 3).filter (fun r => decide (table r = .oddA))) = [] := by
  decide +kernel

theorem band_clear {r : Fin 140} (hr : r ∈ band 3) (h : live (table r) = false) :
    Whole r := clear_in_band verified hr h

#check verified
#check band_exact
#check band_size
#check band_clear
#print axioms verified
#print axioms band_exact
#print axioms band_size
#print axioms band_clear

end Binary73.F4Gate86D
