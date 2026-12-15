import Binary73.F4Trace89
import Binary73.F4T1Band89A
import Binary73.F4T1Band89B
import Binary73.F4T1Band89C
import Binary73.F4T1Band89D
import Binary73.F4T1Band89E
import Binary73.F4T1Band89F
import Binary73.F4T1Band89G
import Binary73.F4T1Band89H
import Binary73.F4T1Band89I
import Binary73.F4T1Band89J
import Binary73.F4T1Band89K

namespace Binary73.F4T1
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51 F4Gate86

set_option maxHeartbeats 9000000
set_option maxRecDepth 32768

/-- Small membership check only. Every band proof is a named constant. -/
theorem order89 : reps = [0,1,2,3,8,9,10,11,20,21,22,23,24,25,26,27,30,31,34,35,40,41,42,43,58,59,62,63,66,67,68,69,70,71,90,91,134,139] := by decide +kernel

theorem checked : AllChecked := by
  intro r hr
  rw [order89] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_0
  · exact row_1
  · exact row_2
  · exact row_3
  · exact row_8
  · exact row_9
  · exact row_10
  · exact row_11
  · exact row_20
  · exact row_21
  · exact row_22
  · exact row_23
  · exact row_24
  · exact row_25
  · exact row_26
  · exact row_27
  · exact row_30
  · exact row_31
  · exact row_34
  · exact row_35
  · exact row_40
  · exact row_41
  · exact row_42
  · exact row_43
  · exact row_58
  · exact row_59
  · exact row_62
  · exact row_63
  · exact row_66
  · exact row_67
  · exact row_68
  · exact row_69
  · exact row_70
  · exact row_71
  · exact row_90
  · exact row_91
  · exact row_134
  · exact row_139

theorem excludes_leaf431 {C : BinaryCode 73} {U : Submodule F C}
    (heavy : Heavy71) (cell : Intrinsic.Cell C U 34)
    (pos : Position C U) : ¬ AtLeaf pos 4 3 1 :=
  excludes_of_checks checked heavy cell pos

#check order89
#check checked
#check excludes_leaf431
#print axioms order89
#print axioms checked
#print axioms excludes_leaf431

end Binary73.F4T1
