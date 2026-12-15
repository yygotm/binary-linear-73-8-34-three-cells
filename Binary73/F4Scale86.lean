import Binary73.F4Gate86A
import Binary73.F4Gate86B
import Binary73.F4Gate86C
import Binary73.F4Gate86D

namespace Binary73.F4Scale86
open F4Gate86 F4Blocks84 F4Outer83

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

theorem band_cover : ∀ r : Fin 140,
    r ∈ band 0 ∨ r ∈ band 1 ∨ r ∈ band 2 ∨ r ∈ band 3 := by
  decide +kernel

/-- Only the four band modules evaluate the physical f rows. -/
theorem actual_table : actual = table := by
  funext r
  rcases band_cover r with h | h | h | h
  · exact F4Gate86A.band_exact h
  · exact F4Gate86B.band_exact h
  · exact F4Gate86C.band_exact h
  · exact F4Gate86D.band_exact h

def missing (g : Fin 140 → Gate) : List (Fin 140) :=
  (List.finRange 140).filter fun r => decide (g r = .noCounts)

def oddOnly (g : Fin 140 → Gate) : List (Fin 140) :=
  (List.finRange 140).filter fun r => decide (g r = .oddA)

def passing (g : Fin 140 → Gate) : List (Fin 140) :=
  (List.finRange 140).filter fun r => live (g r)

theorem missing_iff (r : Fin 140) :
    r ∈ missing actual ↔ fCounts (rowK r) = none := by
  simp only [missing, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
    actual, noCounts_iff]

theorem oddOnly_iff (r : Fin 140) : r ∈ oddOnly actual ↔
    (∃ nf, fCounts (rowK r) = some nf) ∧ countBits 8 (phaseA (rowK r)).val % 2 ≠ 0 := by
  simp only [oddOnly, List.mem_filter, List.mem_finRange, true_and, actual]
  constructor
  · intro h
    exact (oddA_iff _).mp (of_decide_eq_true h)
  · intro h
    exact decide_eq_true ((oddA_iff _).mpr h)

theorem passing_iff (r : Fin 140) : r ∈ passing actual ↔ live (actual r) = true := by
  simp only [passing, List.mem_filter, List.mem_finRange, true_and]

theorem missing_exact : missing actual =
    [28,29,32,33,36,37,56,57,60,61,64,65,84,85,86,87,88,89,92,93,96,97,100,101,104,105,108,109,112,113,114,115,116,117,120,121,124,125,128,129,132,133,136,137] := by
  rw [actual_table]
  decide +kernel

theorem row_counts :
    (missing actual).Nodup ∧ (missing actual).length = 44 ∧
    oddOnly actual = [] ∧ (passing actual).Nodup ∧ (passing actual).length = 96 ∧
    (missing actual).length * 32 * 32 = 45056 := by
  rw [actual_table]
  decide +kernel

theorem missing_clear {r : Fin 140} (hr : r ∈ missing actual) :
    Whole r := by
  have h : actual r = .noCounts :=
    (noCounts_iff (rowK r)).mpr ((missing_iff r).mp hr)
  apply rejected_whole
  rw [h] <;> rfl

theorem missing_tile {r : Fin 140} (hr : r ∈ missing actual) :
    BlockClear (tile r (List.finRange 32) (List.finRange 32)) :=
  whole_block (missing_clear hr) _ _

/-- Distinct outputs on 38 live representatives plus the map onto them
    certify the class count for the full (nf,A,strong) key. -/
theorem representative_counts :
    codes.length = 140 ∧ catalog.length = 38 ∧ reps.length = 38 ∧ reps.Nodup ∧
    (reps.map actual).Nodup ∧ (∀ r : Fin 140, r ∈ reps → live (actual r) = true) := by
  rw [actual_table]
  decide +kernel

theorem represent : ∀ r : Fin 140, live (actual r) = true →
    leader r ∈ reps ∧ actual r = actual (leader r) := by
  rw [actual_table]
  decide +kernel

theorem represented_run {r : Fin 140} (hr : r ∈ passing actual) (b d : Fin 32) :
    runInput 1 0 (inputAt ⟨r,b,d⟩) = runInput 1 0 (inputAt ⟨leader r,b,d⟩) :=
  run_same (represent r ((passing_iff r).mp hr)).2 b d

theorem represented_test {r : Fin 140} (hr : r ∈ passing actual) (b d : Fin 32) :
    optionsAt (inputAt ⟨r,b,d⟩) = optionsAt (inputAt ⟨leader r,b,d⟩) ∧
    testInput (inputAt ⟨r,b,d⟩) = testInput (inputAt ⟨leader r,b,d⟩) :=
  share_projection (represent r ((passing_iff r).mp hr)).2 ((passing_iff r).mp hr) b d

theorem cover_reps (done : ∀ s ∈ reps, Whole s) : Covered := by
  apply cover_by_rows
  intro r
  apply whole_block
  cases h : live (actual r) with
  | false => exact rejected_whole h
  | true =>
    obtain ⟨hs,eq⟩ := represent r h
    intro b d
    exact (clear_same eq b d).mpr (done (leader r) hs b d)

#check band_cover
#check actual_table
#check missing_iff
#check oddOnly_iff
#check passing_iff
#check missing_exact
#check row_counts
#check missing_clear
#check missing_tile
#check representative_counts
#check represent
#check represented_run
#check represented_test
#check cover_reps
#print axioms band_cover
#print axioms actual_table
#print axioms missing_iff
#print axioms oddOnly_iff
#print axioms passing_iff
#print axioms missing_exact
#print axioms row_counts
#print axioms missing_clear
#print axioms missing_tile
#print axioms representative_counts
#print axioms represent
#print axioms represented_run
#print axioms represented_test
#print axioms cover_reps

end Binary73.F4Scale86
