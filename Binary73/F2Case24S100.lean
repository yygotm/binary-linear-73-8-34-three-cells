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
theorem group24_0 : groupOK es24 fs2_0 = true := by decide +kernel
theorem group24_1 : groupOK es24 fs2_1 = true := by decide +kernel
theorem group24_2 : groupOK es24 fs2_2 = true := by decide +kernel
theorem group24_3 : groupOK es24 fs2_3 = true := by decide +kernel
theorem group24_4 : groupOK es24 fs2_4 = true := by decide +kernel
theorem group24_5 : groupOK es24 fs2_5 = true := by decide +kernel
theorem group24_6 : groupOK es24 fs2_6 = true := by decide +kernel
theorem group24_7 : groupOK es24 fs2_7 = true := by decide +kernel
theorem group24_8 : groupOK es24 fs2_8 = true := by decide +kernel

theorem clear24 : Cleared 2 4 := by
  refine assemble_groups f2_exact e24_exact ?_
  intro chunk mem
  simp only [groups2,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact group24_0
  · exact group24_1
  · exact group24_2
  · exact group24_3
  · exact group24_4
  · exact group24_5
  · exact group24_6
  · exact group24_7
  · exact group24_8

#check group24_0
#check group24_1
#check group24_2
#check group24_3
#check group24_4
#check group24_5
#check group24_6
#check group24_7
#check group24_8
#check clear24
#print axioms group24_0
#print axioms group24_1
#print axioms group24_2
#print axioms group24_3
#print axioms group24_4
#print axioms group24_5
#print axioms group24_6
#print axioms group24_7
#print axioms group24_8
#print axioms clear24

end Binary73.F2E1
