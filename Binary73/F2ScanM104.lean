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

open F2E2 (fs2_1 fs2_5 fs2_6 fs2_7 fs2_8 fs2_9 fs2_10)

theorem group21_1 : fs2_1.all (screen 2 1) = true := by decide +kernel
theorem group21_5 : fs2_5.all (screen 2 1) = true := by decide +kernel
theorem group21_6 : fs2_6.all (screen 2 1) = true := by decide +kernel
theorem group21_7 : fs2_7.all (screen 2 1) = true := by decide +kernel
theorem group21_8 : fs2_8.all (screen 2 1) = true := by decide +kernel
theorem group21_9 : fs2_9.all (screen 2 1) = true := by decide +kernel
theorem group21_10 : fs2_10.all (screen 2 1) = true := by decide +kernel

#check group21_1
#check group21_5
#check group21_6
#check group21_7
#check group21_8
#check group21_9
#check group21_10
#print axioms group21_1
#print axioms group21_5
#print axioms group21_6
#print axioms group21_7
#print axioms group21_8
#print axioms group21_9
#print axioms group21_10

end Binary73.F2E5
