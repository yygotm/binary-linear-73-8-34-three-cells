import Binary73.F4Gate86

namespace Binary73.F4Gate86A
open F4Gate86

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

/-- Only the f rows 0 through 34 (inclusive). No mask loop. -/
theorem verified : checkBand 0 = true := by
  decide +kernel

theorem band_exact {r : Fin 140} (hr : r ∈ band 0) : actual r = table r :=
  checked_at verified hr

theorem band_size : (band 0).length = 35 ∧
    ((band 0).filter (fun r => decide (table r = .noCounts))) = [28,29,32,33] ∧
    ((band 0).filter (fun r => decide (table r = .oddA))) = [] := by
  decide +kernel

theorem band_clear {r : Fin 140} (hr : r ∈ band 0) (h : live (table r) = false) :
    Whole r := clear_in_band verified hr h

#check verified
#check band_exact
#check band_size
#check band_clear
#print axioms verified
#print axioms band_exact
#print axioms band_size
#print axioms band_clear

end Binary73.F4Gate86A
