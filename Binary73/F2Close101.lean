import Binary73.F2Roots101
import Binary73.F2Case123S101
import Binary73.F2Case124S101
import Binary73.F2Case125S101
import Binary73.F2Case213S101
import Binary73.F2Case214S101
import Binary73.F2Case215S101
import Binary73.F2Case246S101

namespace Binary73.F2E2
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

theorem checked (r s h : Fin 8) (shape : Shape r s h) : Checked r s h := by
  rcases shape with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact clear123
  · exact clear124
  · exact clear125
  · exact clear213
  · exact clear214
  · exact clear215
  · exact clear246

theorem excludes_leaf224 {C : BinaryCode 73} {U : Submodule F C}
    (heavy : Heavy71) (cell : Intrinsic.Cell C U 34) (pos : Position C U) :
    ¬ AtLeaf pos 2 2 4 := by
  intro leaf
  obtain ⟨ch,fam,r,s,h,G,idx,b,σ,picks,shape,st,_,_,bf,be,sk,data⟩ :=
    coverage224 heavy cell pos leaf
  have p := (cell_iff.mp cell).1
  have frameData : Setup pos ch G b σ := ⟨st,bf,be,sk⟩
  have keep := retained data (checked r s h shape)
  exact reject_frame heavy p (makeFrame p frameData) (actual_exterior p frameData) keep

#check checked
#check excludes_leaf224
#print axioms checked
#print axioms excludes_leaf224

end Binary73.F2E2
