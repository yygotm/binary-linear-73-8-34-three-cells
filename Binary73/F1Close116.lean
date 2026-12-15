import BinaryBasics.Basic
import Binary58.Geometry
import CodeArithmetic.Weight
import Binary73.Types
import Binary73.Intrinsic
import Binary73.Parent51
import Binary73.Position51
import Binary73.Quintets51
import Binary73.Chart51
import Binary73.F1Book116
import Binary73.F1Rows116
import Binary73.F1KeysA116
import Binary73.F1KeysB116
import Binary73.F1KeysC116
import Binary73.F1KeysD116
import Binary73.F1Shared116
import Binary73.F1Check116
import Binary73.F1ETable116
import Binary73.F1Tables113
import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Frame101
import Binary73.F2Roots101
import Binary73.F3Refine93
import Binary73.F3Frame94
import Binary73.F3Inner95
import Binary73.F3Cut96
import Binary73.F4Frame89
import Binary73.F4Bounds89
import Binary73.F4Rad89
import Binary73.F1ScanA116
import Binary73.F1ScanB116
import Binary73.F1ScanC116
import Binary73.F1ScanD116
import Binary73.F1ScanE116
import Binary73.F1ScanF116
import Binary73.F1ScanG116
import Binary73.F1ScanH116
import Binary73.F1ScanI116
import Binary73.F1ScanJ116
import Binary73.F1ScanK116
import Binary73.F1ScanL116
import Binary73.F1ScanM116
import Binary73.F1ScanN116
import Binary73.F1ScanO116
import Binary73.F1ScanP116
import Binary73.F1ScanQ116
import Binary73.F1WitnessA116
import Binary73.F1WitnessB116
import Binary73.F1WitnessC116
import Binary73.F1WitnessD116
import Binary73.F1WitnessE116
import Binary73.F1WitnessF116
import Binary73.F1WitnessG116
import Binary73.F1WitnessH116
import Binary73.F1WitnessI116
import Binary73.F1WitnessJ116
import Binary73.F1WitnessK116
import Binary73.F1WitnessL116
import Binary73.F1WitnessM116
import Binary73.F1WitnessN116
import Binary73.F1WitnessO116
import Binary73.F1WitnessP116
import Binary73.F1WitnessQ116
import Binary73.F1WitnessR116
import Binary73.F1WitnessS116
import Binary73.F1WitnessT116
import Binary73.F1WitnessU116
import Binary73.F1WitnessV116
import Binary73.F1WitnessW116
import Binary73.F1WitnessX116
import Binary73.F1WitnessY116
import Binary73.F1WitnessZ116

namespace Binary73.F1E5
set_option maxHeartbeats 18000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem checked : Checked := by
  refine assemble_groups ?_
  intro chunk mem
  simp only [Binary73.F1E7.groups,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact group0
  · exact group1
  · exact group2
  · exact group3
  · exact group4
  · exact group5
  · exact group6
  · exact group7
  · exact group8
  · exact group9
  · exact group10
  · exact group11
  · exact group12
  · exact group13
  · exact group14
  · exact group15
  · exact group16
  · exact group17
  · exact group18
  · exact group19
  · exact group20
  · exact group21
  · exact group22
  · exact group23
  · exact group24
  · exact group25
  · exact group26
  · exact group27
  · exact group28
  · exact group29
  · exact group30
  · exact group31
  · exact group32
  · exact group33
  · exact group34
  · exact group35
  · exact group36
  · exact group37
  · exact group38
  · exact group39
  · exact group40
  · exact group41
  · exact group42
  · exact group43
  · exact group44
  · exact group45
  · exact group46
  · exact group47
  · exact group48
  · exact group49
  · exact group50
  · exact group51
  · exact group52
  · exact group53
  · exact group54
  · exact group55
  · exact group56
  · exact group57
  · exact group58
  · exact group59

theorem all_roots (q : Binary73.F2E2.Key) (hq : q ∈ survivors) : Pass q := by
  unfold survivors at hq
  obtain ⟨chunk,mem,member⟩ := List.mem_flatten.mp hq
  simp only [stores,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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

open scoped Classical
noncomputable section
variable {C : BinaryBasics.BinaryCode 73} {U : Submodule CodeArithmetic.F C}
    {ch : Binary73.Trunk51.Chart C U} {pos : Binary73.Trunk51.Position C U}

theorem excludes_leaf152 (heavy : Binary73.Heavy71) (cell : Binary73.Intrinsic.Cell C U 34)
    (pos : Binary73.Trunk51.Position C U) : ¬ Binary73.Trunk51.AtLeaf pos 1 5 2 := by
  intro leaf
  obtain ⟨ch,fam,s,h,G,idx,b,σ,picks,shape,st,_,_,bf,be,sk,data⟩ :=
    coverage152 heavy cell pos leaf
  have p := (Binary73.Trunk51.cell_iff.mp cell).1
  have frameData : Binary73.F2E2.Setup pos ch G b σ := ⟨st,bf,be,sk⟩
  exact reject_frame heavy p (Binary73.F2E2.makeFrame p frameData)
    (Binary73.F2E2.actual_exterior p frameData)
    (actual_holds data) (actual_split data) (all_roots _ (listed shape data checked))

end

#check Binary73.F1E5.checked
#check Binary73.F1E5.all_roots
#check Binary73.F1E5.excludes_leaf152

#print axioms Binary73.F1E5.checked
#print axioms Binary73.F1E5.all_roots
#print axioms Binary73.F1E5.excludes_leaf152

end Binary73.F1E5
