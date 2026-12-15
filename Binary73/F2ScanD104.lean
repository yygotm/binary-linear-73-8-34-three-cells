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

open F2E2 (fs1_7 fs1_8)

theorem group12_7_0 : (fs1_7.take 1).all (screen 1 2) = true := by decide +kernel
theorem group12_7_1 : ((fs1_7.drop 1).take 1).all (screen 1 2) = true := by decide +kernel
theorem group12_7_2 : ((fs1_7.drop 2).take 1).all (screen 1 2) = true := by decide +kernel
theorem group12_7_3 : (fs1_7.drop 3).all (screen 1 2) = true := by decide +kernel
theorem group12_7 : fs1_7.all (screen 1 2) = true :=
  four 1 2 fs1_7 group12_7_0 group12_7_1 group12_7_2 group12_7_3

theorem group12_8_0 : (fs1_8.take 1).all (screen 1 2) = true := by decide +kernel
theorem group12_8_1 : ((fs1_8.drop 1).take 1).all (screen 1 2) = true := by decide +kernel
theorem group12_8_2 : ((fs1_8.drop 2).take 1).all (screen 1 2) = true := by decide +kernel
theorem group12_8_3 : (fs1_8.drop 3).all (screen 1 2) = true := by decide +kernel
theorem group12_8 : fs1_8.all (screen 1 2) = true :=
  four 1 2 fs1_8 group12_8_0 group12_8_1 group12_8_2 group12_8_3


#check group12_7_0
#check group12_7_1
#check group12_7_2
#check group12_7_3
#check group12_7
#check group12_8_0
#check group12_8_1
#check group12_8_2
#check group12_8_3
#check group12_8
#print axioms group12_7_0
#print axioms group12_7_1
#print axioms group12_7_2
#print axioms group12_7_3
#print axioms group12_7
#print axioms group12_8_0
#print axioms group12_8_1
#print axioms group12_8_2
#print axioms group12_8_3
#print axioms group12_8

end Binary73.F2E5
