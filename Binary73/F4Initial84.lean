import Binary73.F4Blocks84

namespace Binary73.F4Initial84
open F4Outer83 F4Blocks84

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

/-- Zero-based positions in the three lists, not the numeric mask values. -/
def site : Address := ⟨0,29,0⟩
def part : List Address := tile 0 [29] [0]

theorem site_mem : site ∈ part := by
  change site ∈ [site]
  exact List.mem_cons_self

theorem real_input : inputAt site ∈ inputs := inputAt_mem site

theorem site_fields :
    (inputAt site).bMask = 232 ∧ (inputAt site).cMask = 0 ∧
    phaseStrong (inputAt site).k = 23 ∧ phaseA (inputAt site).k = 232 ∧
    (inputAt site).k = [4,0,1,0,1,0,0,0,1,0,0,0,0,0,0,1] := by
  decide +kernel

/-- No externally supplied premise. In particular the option lists are
    computed from the address and all five pools in the kernel. -/
theorem site_options :
    optionsAt (inputAt site) = some [[1],[1],[1],[1],[1],[1],[4]] := by
  decide +kernel

/-- This uses the pair sums and e rows of the imported modules. -/
theorem site_e :
    passLists 232 23 [[1],[1],[1],[1],[1],[1],[4]] = true := by
  decide +kernel

theorem part_ok : blockOK part = true := by
  unfold blockOK
  apply List.all_eq_true.mpr
  intro a ha
  change a ∈ [site] at ha
  have eq : a = site := List.mem_singleton.mp ha
  subst a
  simp only [testInput, site_options, site_fields.1, site_fields.2.2.1, site_e]

theorem part_clear : BlockClear part := block_sound part_ok

theorem initial_result :
    ∀ y ∈ runInput 1 0 (inputAt site),
      countBits 8 y.tau.val ≠ 3 ∧ countBits 8 y.tau.val ≠ 4 :=
  part_clear site site_mem

#check site_mem
#check real_input
#check site_fields
#check site_options
#check site_e
#check part_ok
#check part_clear
#check initial_result
#print axioms site_mem
#print axioms real_input
#print axioms site_fields
#print axioms site_options
#print axioms site_e
#print axioms part_ok
#print axioms part_clear
#print axioms initial_result

end Binary73.F4Initial84
