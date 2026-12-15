import Binary73.F2Tables100

namespace Binary73.F2E1
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open F4Std65 (place place_apply place_linear)
open F4Cover67 (chartK chartK_eq)
open F4Bridge68 (oldK)
open F3Phase93 F3Point93 F3Transport93 F3Normalize93 F3Diff93 F3Columns93 F3EPairs93
open F3SharedCols93 F3TypeOptions93 F3Refine93 F3OrdinaryPool93 F3Outer93 F3Cache93
open Coincident52 (label7 labForm labForm_val blockSize fullRow spectral validMask)
open FZero (difference extra)
open scoped BigOperators
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false

/- One kernel comparison per eight f signatures. -/
theorem group21_0 : groupOK es21 fs2_0 = true := by decide +kernel
theorem group21_1 : groupOK es21 fs2_1 = true := by decide +kernel
theorem group21_2 : groupOK es21 fs2_2 = true := by decide +kernel
theorem group21_3 : groupOK es21 fs2_3 = true := by decide +kernel
theorem group21_4 : groupOK es21 fs2_4 = true := by decide +kernel
theorem group21_5 : groupOK es21 fs2_5 = true := by decide +kernel
theorem group21_6 : groupOK es21 fs2_6 = true := by decide +kernel
theorem group21_7 : groupOK es21 fs2_7 = true := by decide +kernel
theorem group21_8 : groupOK es21 fs2_8 = true := by decide +kernel

theorem clear21 : Cleared 2 1 := by
  refine assemble_groups f2_exact e21_exact ?_
  intro chunk mem
  simp only [groups2,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact group21_0
  · exact group21_1
  · exact group21_2
  · exact group21_3
  · exact group21_4
  · exact group21_5
  · exact group21_6
  · exact group21_7
  · exact group21_8

#check group21_0
#check group21_1
#check group21_2
#check group21_3
#check group21_4
#check group21_5
#check group21_6
#check group21_7
#check group21_8
#check clear21
#print axioms group21_0
#print axioms group21_1
#print axioms group21_2
#print axioms group21_3
#print axioms group21_4
#print axioms group21_5
#print axioms group21_6
#print axioms group21_7
#print axioms group21_8
#print axioms clear21

end Binary73.F2E1
