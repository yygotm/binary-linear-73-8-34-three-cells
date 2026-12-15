import Binary73.F2ScanA103
import Binary73.F2ScanB103
import Binary73.F2ScanC103
import Binary73.F2ScanD103
import Binary73.F2ScanE103
import Binary73.F2ScanF103
import Binary73.F2ScanG103
import Binary73.F2ScanH103
import Binary73.F2ScanI103
import Binary73.F2ScanJ103
import Binary73.F2WitnessA103
import Binary73.F2WitnessB103
import Binary73.F2WitnessC103
import Binary73.F2WitnessD103
import Binary73.F2WitnessE103
import Binary73.F2WitnessF103
import Binary73.F2WitnessG103
import Binary73.F2WitnessH103
import Binary73.F2WitnessI103
import Binary73.F2WitnessJ103
import Binary73.F2WitnessK103
import Binary73.F2WitnessL103
import Binary73.F2WitnessM103
import Binary73.F2WitnessN103
import Binary73.F2WitnessO103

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

open F2E2 (Key Setup makeFrame actual_exterior groups1 groups2 f1_exact f2_exact)

theorem all_roots (q : Key) (hq : q ∈ survivors) : Pass q := by
  unfold survivors at hq
  obtain ⟨chunk,mem,member⟩ := List.mem_flatten.mp hq
  simp only [blocks,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
  · exact pass12 q member
  · exact pass13 q member
  · exact pass14 q member
  · exact pass15 q member
  · exact pass16 q member
  · exact pass17 q member
  · exact pass18 q member
  · exact pass19 q member
  · exact pass20 q member
  · exact pass21 q member
  · exact pass22 q member
  · exact pass23 q member
  · exact pass24 q member
  · exact pass25 q member
  · exact pass26 q member
  · exact pass27 q member
  · exact pass28 q member
  · exact pass29 q member
  · exact pass30 q member
  · exact pass31 q member
  · exact pass32 q member
  · exact pass33 q member
  · exact pass34 q member
  · exact pass35 q member
  · exact pass36 q member
  · exact pass37 q member
  · exact pass38 q member
  · exact pass39 q member
  · exact pass40 q member

theorem clear1 : Checked 1 := by
  refine assemble_groups f1_exact ?_
  intro chunk mem
  simp only [groups1,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact group1_0
  · exact group1_1
  · exact group1_2
  · exact group1_3
  · exact group1_4
  · exact group1_5
  · exact group1_6
  · exact group1_7
  · exact group1_8
  · exact group1_9
  · exact group1_10
  · exact group1_11
  · exact group1_12
  · exact group1_13
  · exact group1_14
  · exact group1_15
  · exact group1_16
  · exact group1_17
  · exact group1_18
  · exact group1_19
  · exact group1_20
  · exact group1_21

theorem clear2 : Checked 2 := by
  refine assemble_groups f2_exact ?_
  intro chunk mem
  simp only [groups2,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact group2_0
  · exact group2_1
  · exact group2_2
  · exact group2_3
  · exact group2_4
  · exact group2_5
  · exact group2_6
  · exact group2_7
  · exact group2_8
  · exact group2_9
  · exact group2_10
  · exact group2_11
  · exact group2_12
  · exact group2_13
  · exact group2_14
  · exact group2_15
  · exact group2_16
  · exact group2_17

theorem checked (r : Fin 8) (shape : Shape r) : Checked r := by
  rcases shape with rfl|rfl
  · exact clear1
  · exact clear2

theorem excludes_leaf260 {C : BinaryCode 73} {U : Submodule F C}
    (heavy : Heavy71) (cell : Intrinsic.Cell C U 34) (pos : Position C U) :
    ¬ AtLeaf pos 2 6 0 := by
  intro leaf
  obtain ⟨ch,fam,r,G,idx,b,σ,picks,shape,st,_,_,bf,be,sk,data⟩ :=
    coverage260 heavy cell pos leaf
  have p := (cell_iff.mp cell).1
  have frameData : Setup pos ch G b σ := ⟨st,bf,be,sk⟩
  have keep := retained data (checked r shape)
  exact reject_frame heavy p (makeFrame p frameData) (actual_exterior p frameData)
    keep.2.1 keep.2.2 (all_roots _ keep.1)


#check all_roots
#check clear1
#check clear2
#check checked
#check excludes_leaf260
#print axioms all_roots
#print axioms clear1
#print axioms clear2
#print axioms checked
#print axioms excludes_leaf260

end Binary73.F2E6
