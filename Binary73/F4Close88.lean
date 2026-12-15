import Binary73.F4Strip88A
import Binary73.F4Strip88B
import Binary73.F4Strip88C
import Binary73.F4Strip88D
import Binary73.F4Strip88E
import Binary73.F4Strip88F
import Binary73.F4Strip88G
import Binary73.F4Strip88H
import Binary73.F4Strip88I
import Binary73.F4Strip88J
import Binary73.F4Strip88K
import Binary73.F4Strip88L
import Binary73.F4Strip88M
import Binary73.F4Strip88N

namespace Binary73.F4Close88
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open F4Blocks84 F4Gate86 F4Seeds86 F4Join87 F4Window88

set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

/-- Equality to the existing representative list, including order. -/
theorem rep_order : reps =
    [0,1,2,3,8,9,10,11,20,21,22,23,24,25,26,27,30,31,34,35,40,41,42,43,58,59,62,63,66,67,68,69,70,71,90,91,134,139] := by
  decide +kernel

def sizes : List ℕ := (reps.map widths).flatten

/-- Rewrite by the separately verified widths before doing any arithmetic.
    The final reduction sees 304 small numerals and no candidate searches. -/
theorem ledger :
    sizes.length = 304 ∧ sizes.count 124 = 4 ∧ sizes.count 127 = 5 ∧
    sizes.count 128 = 295 ∧ sizes.sum = 38891 := by
  unfold sizes
  rw [rep_order]
  simp only [List.map_cons,List.map_nil,
    F4Strip88A.widths_0, F4Strip88A.widths_1, F4Strip88A.widths_2,
    F4Strip88A.widths_3, F4Strip88B.widths_8, F4Strip88B.widths_9,
    F4Strip88B.widths_10, F4Strip88B.widths_11, F4Strip88C.widths_20,
    F4Strip88C.widths_21, F4Strip88C.widths_22, F4Strip88C.widths_23,
    F4Strip88D.widths_24, F4Strip88D.widths_25, F4Strip88D.widths_26,
    F4Strip88D.widths_27, F4Strip88E.widths_30, F4Strip88F.widths_31,
    F4Strip88E.widths_34, F4Strip88F.widths_35, F4Strip88E.widths_40,
    F4Strip88F.widths_41, F4Strip88G.widths_42, F4Strip88H.widths_43,
    F4Strip88G.widths_58, F4Strip88H.widths_59, F4Strip88I.widths_62,
    F4Strip88J.widths_63, F4Strip88I.widths_66, F4Strip88J.widths_67,
    F4Strip88K.widths_68, F4Strip88L.widths_69, F4Strip88K.widths_70,
    F4Strip88L.widths_71, F4Strip88G.widths_90, F4Strip88H.widths_91,
    F4Strip88M.widths_134, F4Strip88N.widths_139]
  decide +kernel

/-- Each branch below consumes a proved row, not an external pass flag. -/
theorem all_rows (r : Fin 140) (hr : r ∈ reps) : RowDone r := by
  rw [rep_order] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact F4Strip88A.row_0
  · exact F4Strip88A.row_1
  · exact F4Strip88A.row_2
  · exact F4Strip88A.row_3
  · exact F4Strip88B.row_8
  · exact F4Strip88B.row_9
  · exact F4Strip88B.row_10
  · exact F4Strip88B.row_11
  · exact F4Strip88C.row_20
  · exact F4Strip88C.row_21
  · exact F4Strip88C.row_22
  · exact F4Strip88C.row_23
  · exact F4Strip88D.row_24
  · exact F4Strip88D.row_25
  · exact F4Strip88D.row_26
  · exact F4Strip88D.row_27
  · exact F4Strip88E.row_30
  · exact F4Strip88F.row_31
  · exact F4Strip88E.row_34
  · exact F4Strip88F.row_35
  · exact F4Strip88E.row_40
  · exact F4Strip88F.row_41
  · exact F4Strip88G.row_42
  · exact F4Strip88H.row_43
  · exact F4Strip88G.row_58
  · exact F4Strip88H.row_59
  · exact F4Strip88I.row_62
  · exact F4Strip88J.row_63
  · exact F4Strip88I.row_66
  · exact F4Strip88J.row_67
  · exact F4Strip88K.row_68
  · exact F4Strip88L.row_69
  · exact F4Strip88K.row_70
  · exact F4Strip88L.row_71
  · exact F4Strip88G.row_90
  · exact F4Strip88H.row_91
  · exact F4Strip88M.row_134
  · exact F4Strip88N.row_139

theorem after_initial : AfterInitial := by
  intro r hr b
  exact strip_of_row (all_rows r hr) b

theorem remaining : Remaining := remaining_of_strips after_initial

theorem covered : Covered := cover_of_remaining remaining

variable {C : BinaryCode 73} {U : Submodule F C}

theorem excludes_both (heavy : Heavy71) (cell : Intrinsic.Cell C U 34)
    (pos : Position C U) : ¬ AtLeaf pos 4 1 3 ∧ ¬ AtLeaf pos 4 0 4 :=
  excludes_of_cover heavy cell pos covered

theorem excludes_leaf413 (heavy : Heavy71) (cell : Intrinsic.Cell C U 34)
    (pos : Position C U) : ¬ AtLeaf pos 4 1 3 :=
  (excludes_both heavy cell pos).1

theorem excludes_leaf404 (heavy : Heavy71) (cell : Intrinsic.Cell C U 34)
    (pos : Position C U) : ¬ AtLeaf pos 4 0 4 :=
  (excludes_both heavy cell pos).2

#check rep_order
#check ledger
#check all_rows
#check after_initial
#check remaining
#check covered
#check excludes_both
#check excludes_leaf413
#check excludes_leaf404
#print axioms rep_order
#print axioms ledger
#print axioms all_rows
#print axioms after_initial
#print axioms remaining
#print axioms covered
#print axioms excludes_both
#print axioms excludes_leaf413
#print axioms excludes_leaf404

end Binary73.F4Close88
