import Binary73.F2ScanA104
import Binary73.F2ScanB104
import Binary73.F2ScanC104
import Binary73.F2ScanD104
import Binary73.F2ScanE104
import Binary73.F2ScanF104
import Binary73.F2ScanG104
import Binary73.F2ScanH104
import Binary73.F2ScanI104
import Binary73.F2ScanJ104
import Binary73.F2ScanK104
import Binary73.F2ScanL104
import Binary73.F2ScanM104
import Binary73.F2ScanN104
import Binary73.F2ScanO104
import Binary73.F2ScanP104
import Binary73.F2ScanQ104
import Binary73.F2ScanR104
import Binary73.F2ScanS104
import Binary73.F2ScanT104
import Binary73.F2ScanU104
import Binary73.F2Witness00104
import Binary73.F2Witness01104
import Binary73.F2Witness02104
import Binary73.F2Witness03104
import Binary73.F2Witness04104
import Binary73.F2Witness05104
import Binary73.F2Witness06104
import Binary73.F2Witness07104
import Binary73.F2Witness08104
import Binary73.F2Witness09104
import Binary73.F2Witness10104
import Binary73.F2Witness11104
import Binary73.F2Witness12104
import Binary73.F2Witness13104
import Binary73.F2Witness14104
import Binary73.F2Witness15104
import Binary73.F2Witness16104
import Binary73.F2Witness17104
import Binary73.F2Witness18104
import Binary73.F2Witness19104
import Binary73.F2Witness20104
import Binary73.F2Witness21104
import Binary73.F2Witness22104
import Binary73.F2Witness23104
import Binary73.F2Witness24104
import Binary73.F2Witness25104
import Binary73.F2Witness26104
import Binary73.F2Witness27104
import Binary73.F2Witness28104
import Binary73.F2Witness29104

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

open F2E2 (Key Setup makeFrame actual_exterior groups1 groups2 f1_exact f2_exact)
open F2E1 (Shape)

theorem all_roots (q : Key) (hq : q ∈ survivors) : Pass q := by
  unfold survivors at hq
  obtain ⟨chunk,mem,member⟩ := List.mem_flatten.mp hq
  simp only [blocks,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
  · exact pass41 q member
  · exact pass42 q member
  · exact pass43 q member
  · exact pass44 q member
  · exact pass45 q member
  · exact pass46 q member
  · exact pass47 q member
  · exact pass48 q member
  · exact pass49 q member
  · exact pass50 q member
  · exact pass51 q member
  · exact pass52 q member
  · exact pass53 q member
  · exact pass54 q member
  · exact pass55 q member
  · exact pass56 q member
  · exact pass57 q member
  · exact pass58 q member
  · exact pass59 q member
  · exact pass60 q member
  · exact pass61 q member
  · exact pass62 q member
  · exact pass63 q member
  · exact pass64 q member
  · exact pass65 q member
  · exact pass66 q member
  · exact pass67 q member
  · exact pass68 q member
  · exact pass69 q member
  · exact pass70 q member
  · exact pass71 q member
  · exact pass72 q member
  · exact pass73 q member
  · exact pass74 q member
  · exact pass75 q member
  · exact pass76 q member
  · exact pass77 q member

theorem clear12 : Checked 1 2 := by
  refine assemble_groups f1_exact ?_
  intro chunk mem
  simp only [groups1,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact group12_0
  · exact group12_1
  · exact group12_2
  · exact group12_3
  · exact group12_4
  · exact group12_5
  · exact group12_6
  · exact group12_7
  · exact group12_8
  · exact group12_9
  · exact group12_10
  · exact group12_11
  · exact group12_12
  · exact group12_13
  · exact group12_14
  · exact group12_15
  · exact group12_16
  · exact group12_17
  · exact group12_18
  · exact group12_19
  · exact group12_20
  · exact group12_21

theorem clear21 : Checked 2 1 := by
  refine assemble_groups f2_exact ?_
  intro chunk mem
  simp only [groups2,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact group21_0
  · exact group21_1
  · exact group21_2
  · exact group21_3
  · exact group21_4
  · exact group21_5
  · exact group21_6
  · exact group21_7
  · exact group21_8
  · exact group21_9
  · exact group21_10
  · exact group21_11
  · exact group21_12
  · exact group21_13
  · exact group21_14
  · exact group21_15
  · exact group21_16
  · exact group21_17

theorem clear24 : Checked 2 4 := by
  refine assemble_groups f2_exact ?_
  intro chunk mem
  simp only [groups2,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact group24_0
  · exact group24_1
  · exact group24_2
  · exact group24_3
  · exact group24_4
  · exact group24_5
  · exact group24_6
  · exact group24_7
  · exact group24_8
  · exact group24_9
  · exact group24_10
  · exact group24_11
  · exact group24_12
  · exact group24_13
  · exact group24_14
  · exact group24_15
  · exact group24_16
  · exact group24_17

theorem checked (r s : Fin 8) (shape : Shape r s) : Checked r s := by
  rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact clear12
  · exact clear21
  · exact clear24

theorem excludes_leaf251 {C : BinaryCode 73} {U : Submodule F C}
    (heavy : Heavy71) (cell : Intrinsic.Cell C U 34) (pos : Position C U) :
    ¬ AtLeaf pos 2 5 1 := by
  intro leaf
  obtain ⟨ch,fam,r,s,G,idx,b,σ,picks,shape,st,_,_,bf,be,sk,data⟩ :=
    coverage251 heavy cell pos leaf
  have p := (cell_iff.mp cell).1
  have frameData : Setup pos ch G b σ := ⟨st,bf,be,sk⟩
  have keep := retained data (checked r s shape)
  exact reject_frame heavy p (makeFrame p frameData) (actual_exterior p frameData)
    keep.2.1 keep.2.2 (all_roots _ keep.1)

#check all_roots
#check clear12
#check clear21
#check clear24
#check checked
#check excludes_leaf251
#print axioms all_roots
#print axioms clear12
#print axioms clear21
#print axioms clear24
#print axioms checked
#print axioms excludes_leaf251

end Binary73.F2E5
