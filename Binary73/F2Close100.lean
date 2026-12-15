import Binary73.F2Cover100
import Binary73.F2Case12S100
import Binary73.F2Case21S100
import Binary73.F2Case24S100

namespace Binary73.F2E1
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open F4Std65 (place place_apply place_linear)
open F4Cover67 (chartK chartK_eq)
open F4Bridge68 (oldK)
open F3Phase93 F3Point93 F3Transport93 F3Normalize93 F3Diff93 F3Columns93 F3EPairs93
open F3SharedCols93 F3TypeOptions93 F3Refine93 F3OrdinaryPool93 F3Outer93 F3Cache93
open Coincident52 (label7 labForm labForm_val blockSize fullRow spectral validMask)
open FZero (difference extra)
open scoped BigOperators
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false

theorem checked (r s : Fin 8) (shape : Shape r s) : Cleared r s := by
  rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact clear12
  · exact clear21
  · exact clear24

theorem excludes_leaf215 {C : BinaryCode 73} {U : Submodule F C}
    (heavy : Heavy71) (cell : Intrinsic.Cell C U 34) (pos : Position C U) :
    ¬ AtLeaf pos 2 1 5 := by
  intro leaf
  obtain ⟨ch,fam,r,s,G,idx,b,σ,picks,shape,_,_,_,_,_,_,data⟩ :=
    coverage215 heavy cell pos leaf
  exact conflict_sound data (checked r s shape)

#check checked
#check excludes_leaf215
#print axioms checked
#print axioms excludes_leaf215

end Binary73.F2E1
