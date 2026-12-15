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
theorem group12_0 : groupOK es12 fs1_0 = true := by decide +kernel
theorem group12_1 : groupOK es12 fs1_1 = true := by decide +kernel
theorem group12_2 : groupOK es12 fs1_2 = true := by decide +kernel
theorem group12_3 : groupOK es12 fs1_3 = true := by decide +kernel
theorem group12_4 : groupOK es12 fs1_4 = true := by decide +kernel
theorem group12_5 : groupOK es12 fs1_5 = true := by decide +kernel
theorem group12_6 : groupOK es12 fs1_6 = true := by decide +kernel
theorem group12_7 : groupOK es12 fs1_7 = true := by decide +kernel
theorem group12_8 : groupOK es12 fs1_8 = true := by decide +kernel
theorem group12_9 : groupOK es12 fs1_9 = true := by decide +kernel
theorem group12_10 : groupOK es12 fs1_10 = true := by decide +kernel

theorem clear12 : Cleared 1 2 := by
  refine assemble_groups f1_exact e12_exact ?_
  intro chunk mem
  simp only [groups1,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact group12_0
  · exact group12_1
  · exact group12_2
  · exact group12_3
  · exact group12_4
  · exact group12_5
  · exact group12_6
  · exact group12_7
  · exact group12_8
  · exact group12_9
  · exact group12_10

#check group12_0
#check group12_1
#check group12_2
#check group12_3
#check group12_4
#check group12_5
#check group12_6
#check group12_7
#check group12_8
#check group12_9
#check group12_10
#check clear12
#print axioms group12_0
#print axioms group12_1
#print axioms group12_2
#print axioms group12_3
#print axioms group12_4
#print axioms group12_5
#print axioms group12_6
#print axioms group12_7
#print axioms group12_8
#print axioms group12_9
#print axioms group12_10
#print axioms clear12

end Binary73.F2E1
