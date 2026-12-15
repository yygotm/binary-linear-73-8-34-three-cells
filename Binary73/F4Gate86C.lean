import Binary73.F4Gate86

namespace Binary73.F4Gate86C
open F4Gate86

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

/-- Only the f rows 70 through 104 (inclusive). No mask loop. -/
theorem verified : checkBand 2 = true := by
  decide +kernel

theorem band_exact {r : Fin 140} (hr : r ∈ band 2) : actual r = table r :=
  checked_at verified hr

theorem band_size : (band 2).length = 35 ∧
    ((band 2).filter (fun r => decide (table r = .noCounts))) = [84,85,86,87,88,89,92,93,96,97,100,101,104] ∧
    ((band 2).filter (fun r => decide (table r = .oddA))) = [] := by
  decide +kernel

theorem band_clear {r : Fin 140} (hr : r ∈ band 2) (h : live (table r) = false) :
    Whole r := clear_in_band verified hr h

#check verified
#check band_exact
#check band_size
#check band_clear
#print axioms verified
#print axioms band_exact
#print axioms band_size
#print axioms band_clear

end Binary73.F4Gate86C
