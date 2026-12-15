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

open F2E2 (fs2_17)

theorem group24_17_0 : (fs2_17.take 1).all (screen 2 4) = true := by decide +kernel
theorem group24_17_1 : ((fs2_17.drop 1).take 1).all (screen 2 4) = true := by decide +kernel
theorem group24_17_2 : ((fs2_17.drop 2).take 1).all (screen 2 4) = true := by decide +kernel
theorem group24_17_3 : (fs2_17.drop 3).all (screen 2 4) = true := by decide +kernel
theorem group24_17 : fs2_17.all (screen 2 4) = true :=
  four 2 4 fs2_17 group24_17_0 group24_17_1 group24_17_2 group24_17_3


#check group24_17_0
#check group24_17_1
#check group24_17_2
#check group24_17_3
#check group24_17
#print axioms group24_17_0
#print axioms group24_17_1
#print axioms group24_17_2
#print axioms group24_17_3
#print axioms group24_17

end Binary73.F2E5
