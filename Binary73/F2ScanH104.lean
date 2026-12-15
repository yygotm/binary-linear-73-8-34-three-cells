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

open F2E2 (fs1_11 fs1_12 fs1_13 fs1_14 fs1_17 fs1_21)

theorem group12_11 : fs1_11.all (screen 1 2) = true := by decide +kernel
theorem group12_12 : fs1_12.all (screen 1 2) = true := by decide +kernel
theorem group12_13 : fs1_13.all (screen 1 2) = true := by decide +kernel
theorem group12_14 : fs1_14.all (screen 1 2) = true := by decide +kernel
theorem group12_17 : fs1_17.all (screen 1 2) = true := by decide +kernel
theorem group12_21 : fs1_21.all (screen 1 2) = true := by decide +kernel

#check group12_11
#check group12_12
#check group12_13
#check group12_14
#check group12_17
#check group12_21
#print axioms group12_11
#print axioms group12_12
#print axioms group12_13
#print axioms group12_14
#print axioms group12_17
#print axioms group12_21

end Binary73.F2E5
