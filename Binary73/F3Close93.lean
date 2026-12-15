import Binary73.F3Trace93
import Binary73.F3Band93A
import Binary73.F3Band93B
import Binary73.F3Band93C
import Binary73.F3Band93D
import Binary73.F3Band93E

namespace Binary73.F3T5
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

theorem checked : All305 := by
  intro r
  have hr := List.mem_finRange r
  have eq : List.finRange 20 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19] := by decide
  rw [eq] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_0
  · exact row_1
  · exact row_2
  · exact row_3
  · exact row_4
  · exact row_5
  · exact row_6
  · exact row_7
  · exact row_8
  · exact row_9
  · exact row_10
  · exact row_11
  · exact row_12
  · exact row_13
  · exact row_14
  · exact row_15
  · exact row_16
  · exact row_17
  · exact row_18
  · exact row_19

theorem excludes_leaf305 {C : BinaryCode 73} {U : Submodule F C}
    (heavy : Heavy71) (cell : Intrinsic.Cell C U 34)
    (pos : Position C U) : ¬ AtLeaf pos 3 0 5 :=
  conditional305 checked heavy cell pos

#check checked
#check excludes_leaf305
#print axioms checked
#print axioms excludes_leaf305

end Binary73.F3T5
