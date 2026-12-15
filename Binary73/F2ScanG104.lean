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

open F2E2 (fs1_2 fs1_3 fs1_4 fs1_5 fs1_6 fs1_9 fs1_10)

theorem group12_2 : fs1_2.all (screen 1 2) = true := by decide +kernel
theorem group12_3 : fs1_3.all (screen 1 2) = true := by decide +kernel
theorem group12_4 : fs1_4.all (screen 1 2) = true := by decide +kernel
theorem group12_5 : fs1_5.all (screen 1 2) = true := by decide +kernel
theorem group12_6 : fs1_6.all (screen 1 2) = true := by decide +kernel
theorem group12_9 : fs1_9.all (screen 1 2) = true := by decide +kernel
theorem group12_10 : fs1_10.all (screen 1 2) = true := by decide +kernel

#check group12_2
#check group12_3
#check group12_4
#check group12_5
#check group12_6
#check group12_9
#check group12_10
#print axioms group12_2
#print axioms group12_3
#print axioms group12_4
#print axioms group12_5
#print axioms group12_6
#print axioms group12_9
#print axioms group12_10

end Binary73.F2E5
