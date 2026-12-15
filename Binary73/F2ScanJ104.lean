import Binary73.F2Check104
import Binary73.F2Tables101

namespace Binary73.F2E5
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

open F2E2 (fs2_3 fs2_4)

theorem group21_3_0 : (fs2_3.take 1).all (screen 2 1) = true := by decide +kernel
theorem group21_3_1 : ((fs2_3.drop 1).take 1).all (screen 2 1) = true := by decide +kernel
theorem group21_3_2 : ((fs2_3.drop 2).take 1).all (screen 2 1) = true := by decide +kernel
theorem group21_3_3 : (fs2_3.drop 3).all (screen 2 1) = true := by decide +kernel
theorem group21_3 : fs2_3.all (screen 2 1) = true :=
  four 2 1 fs2_3 group21_3_0 group21_3_1 group21_3_2 group21_3_3

theorem group21_4_0 : (fs2_4.take 1).all (screen 2 1) = true := by decide +kernel
theorem group21_4_1 : ((fs2_4.drop 1).take 1).all (screen 2 1) = true := by decide +kernel
theorem group21_4_2 : ((fs2_4.drop 2).take 1).all (screen 2 1) = true := by decide +kernel
theorem group21_4_3 : (fs2_4.drop 3).all (screen 2 1) = true := by decide +kernel
theorem group21_4 : fs2_4.all (screen 2 1) = true :=
  four 2 1 fs2_4 group21_4_0 group21_4_1 group21_4_2 group21_4_3


#check group21_3_0
#check group21_3_1
#check group21_3_2
#check group21_3_3
#check group21_3
#check group21_4_0
#check group21_4_1
#check group21_4_2
#check group21_4_3
#check group21_4
#print axioms group21_3_0
#print axioms group21_3_1
#print axioms group21_3_2
#print axioms group21_3_3
#print axioms group21_3
#print axioms group21_4_0
#print axioms group21_4_1
#print axioms group21_4_2
#print axioms group21_4_3
#print axioms group21_4

end Binary73.F2E5
