import Binary73.F2Check103
import Binary73.F2Tables101

namespace Binary73.F2E6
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

open F2E2 (fs2_2 fs2_3 fs2_0)

theorem group2_2_0 : (fs2_2.take 1).all (screen 2) = true := by decide +kernel
theorem group2_2_1 : ((fs2_2.drop 1).take 1).all (screen 2) = true := by decide +kernel
theorem group2_2_2 : ((fs2_2.drop 2).take 1).all (screen 2) = true := by decide +kernel
theorem group2_2_3 : (fs2_2.drop 3).all (screen 2) = true := by decide +kernel
theorem group2_2 : fs2_2.all (screen 2) = true :=
  four 2 fs2_2 group2_2_0 group2_2_1 group2_2_2 group2_2_3

theorem group2_3_0 : (fs2_3.take 1).all (screen 2) = true := by decide +kernel
theorem group2_3_1 : ((fs2_3.drop 1).take 1).all (screen 2) = true := by decide +kernel
theorem group2_3_2 : ((fs2_3.drop 2).take 1).all (screen 2) = true := by decide +kernel
theorem group2_3_3 : (fs2_3.drop 3).all (screen 2) = true := by decide +kernel
theorem group2_3 : fs2_3.all (screen 2) = true :=
  four 2 fs2_3 group2_3_0 group2_3_1 group2_3_2 group2_3_3

theorem group2_0_0 : (fs2_0.take 1).all (screen 2) = true := by decide +kernel
theorem group2_0_1 : ((fs2_0.drop 1).take 1).all (screen 2) = true := by decide +kernel
theorem group2_0_2 : ((fs2_0.drop 2).take 1).all (screen 2) = true := by decide +kernel
theorem group2_0_3 : (fs2_0.drop 3).all (screen 2) = true := by decide +kernel
theorem group2_0 : fs2_0.all (screen 2) = true :=
  four 2 fs2_0 group2_0_0 group2_0_1 group2_0_2 group2_0_3


#check group2_2_0
#check group2_2_1
#check group2_2_2
#check group2_2_3
#check group2_2
#check group2_3_0
#check group2_3_1
#check group2_3_2
#check group2_3_3
#check group2_3
#check group2_0_0
#check group2_0_1
#check group2_0_2
#check group2_0_3
#check group2_0
#print axioms group2_2_0
#print axioms group2_2_1
#print axioms group2_2_2
#print axioms group2_2_3
#print axioms group2_2
#print axioms group2_3_0
#print axioms group2_3_1
#print axioms group2_3_2
#print axioms group2_3_3
#print axioms group2_3
#print axioms group2_0_0
#print axioms group2_0_1
#print axioms group2_0_2
#print axioms group2_0_3
#print axioms group2_0

end Binary73.F2E6
