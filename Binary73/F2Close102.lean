import Binary73.F2Case1234S102
import Binary73.F2Case1246S102
import Binary73.F2Case1247S102
import Binary73.F2Case2134S102
import Binary73.F2Case2135S102
import Binary73.F2Case2145S102
import Binary73.F2Case2146S102
import Binary73.F2WitnessA102
import Binary73.F2WitnessB102
import Binary73.F2WitnessC102
import Binary73.F2WitnessD102
import Binary73.F2WitnessE102
import Binary73.F2WitnessF102

namespace Binary73.F2E3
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

open F2E2 (Key Setup makeFrame actual_exterior)

theorem all_roots (q : Key) (hq : q ∈ survivors) : Pass q := by
  unfold survivors at hq
  obtain ⟨chunk,mem,member⟩ := List.mem_flatten.mp hq
  simp only [blocks,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact pass0 q member
  · exact pass1 q member
  · exact pass2 q member
  · exact pass3 q member
  · exact pass4 q member
  · exact pass5 q member
  · exact pass6 q member
  · exact pass7 q member
  · exact pass8 q member
  · exact pass9 q member
  · exact pass10 q member
  · exact pass11 q member

theorem checked (r s h w : Fin 8) (shape : Shape r s h w) : Checked r s h w := by
  rcases shape with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · exact clear1234
  · exact clear1246
  · exact clear1247
  · exact clear2134
  · exact clear2135
  · exact clear2145
  · exact clear2146

theorem excludes_leaf233 {C : BinaryCode 73} {U : Submodule F C}
    (heavy : Heavy71) (cell : Intrinsic.Cell C U 34) (pos : Position C U) :
    ¬ AtLeaf pos 2 3 3 := by
  intro leaf
  obtain ⟨ch,fam,r,s,h,w,G,idx,b,σ,picks,shape,st,_,_,bf,be,sk,data⟩ :=
    coverage233 heavy cell pos leaf
  have p := (cell_iff.mp cell).1
  have frameData : Setup pos ch G b σ := ⟨st,bf,be,sk⟩
  have keep := retained data (checked r s h w shape)
  exact reject_frame heavy p (makeFrame p frameData) (actual_exterior p frameData)
    keep.2 (all_roots _ keep.1)

#check all_roots
#check checked
#check excludes_leaf233
#print axioms all_roots
#print axioms checked
#print axioms excludes_leaf233

end Binary73.F2E3
