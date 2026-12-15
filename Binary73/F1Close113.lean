import BinaryBasics.Basic
import CodeArithmetic.Weight
import Binary73.Types
import Binary73.Intrinsic
import Binary73.Parent51
import Binary73.Position51
import Binary73.Quintets51
import Binary73.F2Frame101
import Binary73.F2Pin103
import Binary73.F1Chart113
import Binary73.F1Check113
import Binary73.F1Tables113
import Binary73.F1Budget113
import Binary73.F1ScanA113
import Binary73.F1ScanB113
import Binary73.F1ScanC113
import Binary73.F1ScanD113
import Binary73.F1ScanE113
import Binary73.F1ScanF113
import Binary73.F1ScanG113
import Binary73.F1ScanH113
import Binary73.F1ScanI113
import Binary73.F1ScanJ113
import Binary73.F1ScanK113
import Binary73.F1ScanL113
import Binary73.F1ScanM113
import Binary73.F1ScanN113
import Binary73.F1ScanO113
import Binary73.F1ScanP113

namespace Binary73.F1E7
set_option maxHeartbeats 18000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem checked : Checked 0 := by
  refine assemble_groups f_exact ?_
  intro chunk mem
  simp only [groups,List.mem_cons,List.not_mem_nil,or_false] at mem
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

theorem excludes_leaf170 {C : BinaryBasics.BinaryCode 73}
    {U : Submodule CodeArithmetic.F C} (heavy : Binary73.Heavy71)
    (cell : Binary73.Intrinsic.Cell C U 34) (pos : Binary73.Trunk51.Position C U) :
    ¬ Binary73.Trunk51.AtLeaf pos 1 7 0 := by
  intro leaf
  obtain ⟨ch,fam,G,idx,b,σ,picks,st,_,_,bf,be,sk,data⟩ :=
    coverage170 heavy cell pos leaf
  have p := (Binary73.Trunk51.cell_iff.mp cell).1
  have frameData : Binary73.F2E2.Setup pos ch G b σ := ⟨st,bf,be,sk⟩
  exact reject_frame heavy p (Binary73.F2E2.makeFrame p frameData)
    (listed data checked) (Binary73.F2E6.actual_holds data)

#check Binary73.F1E7.checked
#check Binary73.F1E7.excludes_leaf170

#print axioms Binary73.F1E7.checked
#print axioms Binary73.F1E7.excludes_leaf170

end Binary73.F1E7
