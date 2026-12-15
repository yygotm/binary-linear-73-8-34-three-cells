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

open F2E2 (fs2_15 fs2_16 fs2_17)

theorem group2_15_0 : (fs2_15.take 1).all (screen 2) = true := by decide +kernel
theorem group2_15_1 : ((fs2_15.drop 1).take 1).all (screen 2) = true := by decide +kernel
theorem group2_15_2 : ((fs2_15.drop 2).take 1).all (screen 2) = true := by decide +kernel
theorem group2_15_3 : (fs2_15.drop 3).all (screen 2) = true := by decide +kernel
theorem group2_15 : fs2_15.all (screen 2) = true :=
  four 2 fs2_15 group2_15_0 group2_15_1 group2_15_2 group2_15_3

theorem group2_16_0 : (fs2_16.take 1).all (screen 2) = true := by decide +kernel
theorem group2_16_1 : ((fs2_16.drop 1).take 1).all (screen 2) = true := by decide +kernel
theorem group2_16_2 : ((fs2_16.drop 2).take 1).all (screen 2) = true := by decide +kernel
theorem group2_16_3 : (fs2_16.drop 3).all (screen 2) = true := by decide +kernel
theorem group2_16 : fs2_16.all (screen 2) = true :=
  four 2 fs2_16 group2_16_0 group2_16_1 group2_16_2 group2_16_3

theorem group2_17_0 : (fs2_17.take 1).all (screen 2) = true := by decide +kernel
theorem group2_17_1 : ((fs2_17.drop 1).take 1).all (screen 2) = true := by decide +kernel
theorem group2_17_2 : ((fs2_17.drop 2).take 1).all (screen 2) = true := by decide +kernel
theorem group2_17_3 : (fs2_17.drop 3).all (screen 2) = true := by decide +kernel
theorem group2_17 : fs2_17.all (screen 2) = true :=
  four 2 fs2_17 group2_17_0 group2_17_1 group2_17_2 group2_17_3


#check group2_15_0
#check group2_15_1
#check group2_15_2
#check group2_15_3
#check group2_15
#check group2_16_0
#check group2_16_1
#check group2_16_2
#check group2_16_3
#check group2_16
#check group2_17_0
#check group2_17_1
#check group2_17_2
#check group2_17_3
#check group2_17
#print axioms group2_15_0
#print axioms group2_15_1
#print axioms group2_15_2
#print axioms group2_15_3
#print axioms group2_15
#print axioms group2_16_0
#print axioms group2_16_1
#print axioms group2_16_2
#print axioms group2_16_3
#print axioms group2_16
#print axioms group2_17_0
#print axioms group2_17_1
#print axioms group2_17_2
#print axioms group2_17_3
#print axioms group2_17

end Binary73.F2E6
