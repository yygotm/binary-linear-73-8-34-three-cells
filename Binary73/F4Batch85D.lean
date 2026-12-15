import Binary73.F4Blocks84

namespace Binary73.F4Batch85D
open F4Outer83 F4Blocks84
open F4ERefine82 (tuples)

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

/-- Zero-based positions in the three lists, not the numeric mask values. -/
def site : Address := ⟨139,30,30⟩
def part : List Address := tile 139 [30] [30]

theorem site_mem : site ∈ part := by
  change site ∈ [site]
  exact List.mem_cons_self

theorem real_input : inputAt site ∈ inputs := inputAt_mem site

theorem site_fields :
    (inputAt site).bMask = 240 ∧ (inputAt site).cMask = 240 ∧
    phaseStrong (inputAt site).k = 51 ∧ phaseA (inputAt site).k = 240 ∧
    (inputAt site).k = [0,0,0,0,0,0,0,0,3,1,0,0,4,0,0,0] := by
  decide +kernel

/-- Keep the raw order, including repeated counts from distinct profiles. -/
def rawOpts : List (List ℕ) := [[2],[0,0,3,3],[0,1,0,1,4],[2],[2],[1,0,1],[0,3,4,3,4]]

def shortOpts : List (List ℕ) := [[2],[0,3],[0,1,4],[2],[2],[0,1],[0,3,4]]

theorem site_options :
    optionsAt (inputAt site) = some rawOpts := by
  decide +kernel

/-- Check all 300 occurrences against the 36 shorter-list tuples.
    Only inclusion in this direction is used. -/
theorem tuple_cover :
    (tuples rawOpts).all (fun xs => decide (xs ∈ tuples shortOpts)) = true := by
  decide +kernel

theorem short_e : passLists 240 51 shortOpts = true := by
  decide +kernel

/-- The same list xs and the same successful decode are used on both sides. -/
theorem pass_of_cover {B strong : Fin 256} {raw short : List (List ℕ)}
    (sub : (tuples raw).all (fun xs => decide (xs ∈ tuples short)) = true)
    (ok : passLists B strong short = true) :
    passLists B strong raw = true := by
  unfold passLists at ok ⊢
  apply List.all_eq_true.mpr
  intro ns hn
  obtain ⟨xs,hx,decode⟩ := List.mem_filterMap.mp hn
  have mem : xs ∈ tuples short := of_decide_eq_true (List.all_eq_true.mp sub xs hx)
  exact List.all_eq_true.mp ok ns (List.mem_filterMap.mpr ⟨xs,mem,decode⟩)

theorem site_e : passLists 240 51 rawOpts = true :=
  pass_of_cover tuple_cover short_e

theorem part_ok : blockOK part = true := by
  unfold blockOK
  apply List.all_eq_true.mpr
  intro a ha
  change a ∈ [site] at ha
  have eq : a = site := List.mem_singleton.mp ha
  subst a
  simp only [testInput, site_options, site_fields.1, site_fields.2.2.1, site_e]

theorem part_clear : BlockClear part := block_sound part_ok

theorem site_result :
    ∀ y ∈ runInput 1 0 (inputAt site),
      countBits 8 y.tau.val ≠ 3 ∧ countBits 8 y.tau.val ≠ 4 :=
  part_clear site site_mem

#check site_mem
#check real_input
#check site_fields
#check site_options
#check tuple_cover
#check short_e
#check pass_of_cover
#check site_e
#check part_ok
#check part_clear
#check site_result
#print axioms site_mem
#print axioms real_input
#print axioms site_fields
#print axioms site_options
#print axioms tuple_cover
#print axioms short_e
#print axioms pass_of_cover
#print axioms site_e
#print axioms part_ok
#print axioms part_clear
#print axioms site_result

end Binary73.F4Batch85D
