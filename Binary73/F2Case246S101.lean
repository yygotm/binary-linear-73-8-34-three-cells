import Binary73.F2Tables101

namespace Binary73.F2E2
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open F4Std65 (place place_apply place_linear)
open F4Cover67 (chartK chartK_eq)
open F4Bridge68 (oldK)
open F3Phase93 F3Point93 F3Transport93 F3Normalize93 F3Diff93 F3Columns93 F3EPairs93
open F3SharedCols93 F3TypeOptions93 F3Refine93 F3OrdinaryPool93 F3Outer93 F3Cache93
open Coincident52 (label7 labForm labForm_val blockSize fullRow spectral validMask)
open FZero (difference extra)
open scoped BigOperators
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

def es246 : List Line := [
  (0,[3,3,0,3,2,2,1],[0,4,6,0,2,2,0,0,0,2,0,2,1,1,0,0]),
  (0,[2,3,1,3,3,2,0],[0,4,6,0,2,2,0,0,0,2,0,2,0,0,1,1]),
  (0,[2,3,1,3,1,2,2],[0,4,6,0,1,1,1,1,0,2,0,2,1,1,0,0]),
  (0,[1,3,2,3,2,2,1],[0,4,6,0,1,1,1,1,0,2,0,2,0,0,1,1]),
  (0,[3,3,0,2,1,3,2],[0,4,6,0,1,1,0,0,0,2,0,2,2,2,0,0]),
  (0,[2,3,1,2,2,3,1],[0,4,6,0,1,1,0,0,0,2,0,2,1,1,1,1]),
  (0,[1,3,2,2,3,3,0],[0,4,6,0,1,1,0,0,0,2,0,2,0,0,2,2]),
  (0,[1,3,2,3,0,2,3],[0,4,6,0,0,0,2,2,0,2,0,2,1,1,0,0]),
  (0,[0,3,3,3,1,2,2],[0,4,6,0,0,0,2,2,0,2,0,2,0,0,1,1]),
  (0,[2,3,1,2,0,3,3],[0,4,6,0,0,0,1,1,0,2,0,2,2,2,0,0]),
  (0,[1,3,2,2,1,3,2],[0,4,6,0,0,0,1,1,0,2,0,2,1,1,1,1]),
  (0,[0,3,3,2,2,3,1],[0,4,6,0,0,0,1,1,0,2,0,2,0,0,2,2]),
  (12,[1,1,0,1,2,1,2],[0,1,4,0,0,3,2,0,1,0,0,4,0,3,2,0]),
  (20,[3,3,3,3,1,2,1],[0,5,5,0,0,2,0,2,2,2,0,0,1,0,1,0]),
  (20,[2,3,2,3,2,2,2],[0,5,5,0,0,2,0,2,1,1,1,1,1,0,1,0]),
  (20,[3,2,2,3,1,3,2],[0,5,5,0,0,2,0,2,1,1,0,0,2,1,1,0]),
  (20,[2,2,3,3,2,3,1],[0,5,5,0,0,2,0,2,1,1,0,0,1,0,2,1]),
  (20,[1,3,1,3,3,2,3],[0,5,5,0,0,2,0,2,0,0,2,2,1,0,1,0]),
  (20,[2,2,1,3,2,3,3],[0,5,5,0,0,2,0,2,0,0,1,1,2,1,1,0]),
  (20,[1,2,2,3,3,3,2],[0,5,5,0,0,2,0,2,0,0,1,1,1,0,2,1]),
  (24,[2,1,2,1,4,1,1],[0,3,2,0,0,4,1,0,2,0,0,3,0,1,4,0]),
  (36,[2,1,2,1,0,1,1],[0,1,4,0,2,0,0,3,0,4,1,0,0,3,2,0]),
  (48,[1,1,4,1,2,1,2],[0,3,2,0,1,0,0,4,0,3,2,0,0,1,4,0]),
  (68,[3,2,2,3,2,3,1],[0,5,5,0,2,1,1,0,1,1,0,0,0,2,0,2]),
  (68,[2,2,1,3,3,3,2],[0,5,5,0,2,1,1,0,0,0,1,1,0,2,0,2]),
  (68,[2,2,3,3,1,3,2],[0,5,5,0,1,0,2,1,1,1,0,0,0,2,0,2]),
  (68,[1,2,2,3,2,3,3],[0,5,5,0,1,0,2,1,0,0,1,1,0,2,0,2]),
  (68,[3,3,3,2,1,3,1],[0,5,5,0,1,0,1,0,2,2,0,0,0,2,0,2]),
  (68,[2,3,2,2,2,3,2],[0,5,5,0,1,0,1,0,1,1,1,1,0,2,0,2]),
  (68,[1,3,1,2,3,3,3],[0,5,5,0,1,0,1,0,0,0,2,2,0,2,0,2]),
  (72,[2,1,2,1,1,1,4],[0,3,2,0,0,1,4,0,2,0,0,3,0,4,1,0]),
  (80,[4,3,3,3,4,2,1],[0,7,3,0,2,2,0,0,2,1,1,0,0,0,1,1]),
  (80,[4,3,1,3,4,2,3],[0,7,3,0,2,2,0,0,1,0,2,1,1,1,0,0]),
  (80,[4,2,2,3,4,3,2],[0,7,3,0,2,2,0,0,1,0,1,0,1,1,1,1]),
  (80,[4,3,3,3,2,2,3],[0,7,3,0,1,1,1,1,2,1,1,0,1,1,0,0]),
  (80,[3,3,4,3,3,2,2],[0,7,3,0,1,1,1,1,2,1,1,0,0,0,1,1]),
  (80,[3,3,2,3,3,2,4],[0,7,3,0,1,1,1,1,1,0,2,1,1,1,0,0]),
  (80,[2,3,3,3,4,2,3],[0,7,3,0,1,1,1,1,1,0,2,1,0,0,1,1]),
  (80,[4,2,2,3,2,3,4],[0,7,3,0,1,1,1,1,1,0,1,0,2,2,0,0]),
  (80,[3,2,3,3,3,3,3],[0,7,3,0,1,1,1,1,1,0,1,0,1,1,1,1]),
  (80,[2,2,4,3,4,3,2],[0,7,3,0,1,1,1,1,1,0,1,0,0,0,2,2]),
  (80,[4,3,3,2,3,3,2],[0,7,3,0,1,1,0,0,2,1,1,0,1,1,1,1]),
  (80,[3,3,4,2,4,3,1],[0,7,3,0,1,1,0,0,2,1,1,0,0,0,2,2]),
  (80,[4,3,1,2,3,3,4],[0,7,3,0,1,1,0,0,1,0,2,1,2,2,0,0]),
  (80,[3,3,2,2,4,3,3],[0,7,3,0,1,1,0,0,1,0,2,1,1,1,1,1]),
  (80,[3,3,4,3,1,2,4],[0,7,3,0,0,0,2,2,2,1,1,0,1,1,0,0]),
  (80,[1,3,4,3,3,2,4],[0,7,3,0,0,0,2,2,1,0,2,1,0,0,1,1]),
  (80,[2,2,4,3,2,3,4],[0,7,3,0,0,0,2,2,1,0,1,0,1,1,1,1]),
  (80,[4,3,3,2,1,3,4],[0,7,3,0,0,0,1,1,2,1,1,0,2,2,0,0]),
  (80,[3,3,4,2,2,3,3],[0,7,3,0,0,0,1,1,2,1,1,0,1,1,1,1]),
  (80,[2,3,3,2,3,3,4],[0,7,3,0,0,0,1,1,1,0,2,1,1,1,1,1]),
  (80,[1,3,4,2,4,3,3],[0,7,3,0,0,0,1,1,1,0,2,1,0,0,2,2]),
  (92,[4,1,3,1,2,1,2],[0,4,1,0,0,3,2,0,4,0,0,1,0,3,2,0]),
  (96,[4,1,1,1,2,1,2],[0,3,2,0,4,0,0,1,0,3,2,0,0,4,1,0]),
  (116,[2,1,2,1,3,1,4],[0,4,1,0,2,0,0,3,0,1,4,0,0,3,2,0]),
  (132,[2,1,2,1,1,1,0],[0,1,4,0,0,3,2,0,0,4,1,0,2,0,0,3]),
  (144,[4,1,1,1,2,1,2],[0,3,2,0,0,4,1,0,0,3,2,0,4,0,0,1]),
  (172,[4,1,3,1,2,1,2],[4,0,0,1,0,3,2,0,0,4,1,0,0,3,2,0]),
  (184,[2,1,2,1,3,1,0],[2,0,0,3,0,4,1,0,0,3,2,0,0,1,4,0]),
  (192,[1,1,4,1,2,1,2],[0,3,2,0,0,1,4,0,0,3,2,0,1,0,0,4]),
  (212,[2,1,2,1,4,1,3],[0,4,1,0,0,3,2,0,0,1,4,0,2,0,0,3]),
  (232,[2,1,2,1,0,1,3],[2,0,0,3,0,1,4,0,0,3,2,0,0,4,1,0]),
  (252,[1,1,0,1,2,1,2],[1,0,0,4,0,3,2,0,0,1,4,0,0,3,2,0])]

theorem e246_exact : eList 2 4 6 = es246 := by decide +kernel

theorem group246_0 : groupOK es246 fs2_0 = true := by decide +kernel
theorem group246_1 : groupOK es246 fs2_1 = true := by decide +kernel
theorem group246_2 : groupOK es246 fs2_2 = true := by decide +kernel
theorem group246_3 : groupOK es246 fs2_3 = true := by decide +kernel
theorem group246_4 : groupOK es246 fs2_4 = true := by decide +kernel
theorem group246_5 : groupOK es246 fs2_5 = true := by decide +kernel
theorem group246_6 : groupOK es246 fs2_6 = true := by decide +kernel
theorem group246_7 : groupOK es246 fs2_7 = true := by decide +kernel
theorem group246_8 : groupOK es246 fs2_8 = true := by decide +kernel
theorem group246_9 : groupOK es246 fs2_9 = true := by decide +kernel
theorem group246_10 : groupOK es246 fs2_10 = true := by decide +kernel
theorem group246_11 : groupOK es246 fs2_11 = true := by decide +kernel
theorem group246_12 : groupOK es246 fs2_12 = true := by decide +kernel
theorem group246_13 : groupOK es246 fs2_13 = true := by decide +kernel
theorem group246_14 : groupOK es246 fs2_14 = true := by decide +kernel
theorem group246_15 : groupOK es246 fs2_15 = true := by decide +kernel
theorem group246_16 : groupOK es246 fs2_16 = true := by decide +kernel
theorem group246_17 : groupOK es246 fs2_17 = true := by decide +kernel

theorem clear246 : Checked 2 4 6 := by
  refine assemble_groups f2_exact e246_exact ?_
  intro chunk mem
  simp only [groups2,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact group246_0
  · exact group246_1
  · exact group246_2
  · exact group246_3
  · exact group246_4
  · exact group246_5
  · exact group246_6
  · exact group246_7
  · exact group246_8
  · exact group246_9
  · exact group246_10
  · exact group246_11
  · exact group246_12
  · exact group246_13
  · exact group246_14
  · exact group246_15
  · exact group246_16
  · exact group246_17

#check e246_exact
#check group246_0
#check group246_1
#check group246_2
#check group246_3
#check group246_4
#check group246_5
#check group246_6
#check group246_7
#check group246_8
#check group246_9
#check group246_10
#check group246_11
#check group246_12
#check group246_13
#check group246_14
#check group246_15
#check group246_16
#check group246_17
#check clear246
#print axioms e246_exact
#print axioms group246_0
#print axioms group246_1
#print axioms group246_2
#print axioms group246_3
#print axioms group246_4
#print axioms group246_5
#print axioms group246_6
#print axioms group246_7
#print axioms group246_8
#print axioms group246_9
#print axioms group246_10
#print axioms group246_11
#print axioms group246_12
#print axioms group246_13
#print axioms group246_14
#print axioms group246_15
#print axioms group246_16
#print axioms group246_17
#print axioms clear246

end Binary73.F2E2
