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

open F2E2 (fs1_2 fs1_3 fs1_4 fs1_5 fs1_6 fs1_9 fs1_10 fs1_11 fs1_12 fs1_13 fs1_14 fs1_17 fs1_21 fs2_1 fs2_5 fs2_6 fs2_7 fs2_8 fs2_9 fs2_10 fs2_11 fs2_12)

theorem group1_2 : fs1_2.all (screen 1) = true := by decide +kernel
theorem group1_3 : fs1_3.all (screen 1) = true := by decide +kernel
theorem group1_4 : fs1_4.all (screen 1) = true := by decide +kernel
theorem group1_5 : fs1_5.all (screen 1) = true := by decide +kernel
theorem group1_6 : fs1_6.all (screen 1) = true := by decide +kernel
theorem group1_9 : fs1_9.all (screen 1) = true := by decide +kernel
theorem group1_10 : fs1_10.all (screen 1) = true := by decide +kernel
theorem group1_11 : fs1_11.all (screen 1) = true := by decide +kernel
theorem group1_12 : fs1_12.all (screen 1) = true := by decide +kernel
theorem group1_13 : fs1_13.all (screen 1) = true := by decide +kernel
theorem group1_14 : fs1_14.all (screen 1) = true := by decide +kernel
theorem group1_17 : fs1_17.all (screen 1) = true := by decide +kernel
theorem group1_21 : fs1_21.all (screen 1) = true := by decide +kernel
theorem group2_1 : fs2_1.all (screen 2) = true := by decide +kernel
theorem group2_5 : fs2_5.all (screen 2) = true := by decide +kernel
theorem group2_6 : fs2_6.all (screen 2) = true := by decide +kernel
theorem group2_7 : fs2_7.all (screen 2) = true := by decide +kernel
theorem group2_8 : fs2_8.all (screen 2) = true := by decide +kernel
theorem group2_9 : fs2_9.all (screen 2) = true := by decide +kernel
theorem group2_10 : fs2_10.all (screen 2) = true := by decide +kernel
theorem group2_11 : fs2_11.all (screen 2) = true := by decide +kernel
theorem group2_12 : fs2_12.all (screen 2) = true := by decide +kernel

#check group1_2
#check group1_3
#check group1_4
#check group1_5
#check group1_6
#check group1_9
#check group1_10
#check group1_11
#check group1_12
#check group1_13
#check group1_14
#check group1_17
#check group1_21
#check group2_1
#check group2_5
#check group2_6
#check group2_7
#check group2_8
#check group2_9
#check group2_10
#check group2_11
#check group2_12
#print axioms group1_2
#print axioms group1_3
#print axioms group1_4
#print axioms group1_5
#print axioms group1_6
#print axioms group1_9
#print axioms group1_10
#print axioms group1_11
#print axioms group1_12
#print axioms group1_13
#print axioms group1_14
#print axioms group1_17
#print axioms group1_21
#print axioms group2_1
#print axioms group2_5
#print axioms group2_6
#print axioms group2_7
#print axioms group2_8
#print axioms group2_9
#print axioms group2_10
#print axioms group2_11
#print axioms group2_12

end Binary73.F2E6
