import BinaryBasics.Basic
import Binary58.Geometry
import CodeArithmetic.Weight
import Binary73.Types
import Binary73.Intrinsic
import Binary73.Parent51
import Binary73.Position51
import Binary73.Quintets51
import Binary73.Chart51
import Binary73.F1Book114
import Binary73.F1Rows115
import Binary73.F1Keys115
import Binary73.F1Shared115
import Binary73.F1Check115
import Binary73.F1ETable115
import Binary73.F1Tables113
import Binary73.F1Test115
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
import Binary73.F1ScanA115
import Binary73.F1ScanB115
import Binary73.F1ScanC115
import Binary73.F1ScanD115
import Binary73.F1ScanE115
import Binary73.F1ScanF115
import Binary73.F1ScanG115
import Binary73.F1ScanH115
import Binary73.F1ScanI115
import Binary73.F1ScanJ115
import Binary73.F1ScanK115
import Binary73.F1ScanL115
import Binary73.F1ScanM115
import Binary73.F1ScanN115
import Binary73.F1ScanO115
import Binary73.F1ScanP115
import Binary73.F1ScanQ115
import Binary73.F1RootA115
import Binary73.F1RootB115
import Binary73.F1RootC115
import Binary73.F1RootD115
import Binary73.F1RootE115
import Binary73.F1RootF115
import Binary73.F1RootG115
import Binary73.F1RootH115
import Binary73.F1RootI115

namespace Binary73.F1E4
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

theorem all_roots (q : Binary73.F2E2.Key) (mem : q ∈ survivors) :
    ∃ i : Fin 16, Witness q i := by
  simp only [survivors,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨14,root0⟩
  · exact ⟨14,root1⟩
  · exact ⟨14,root2⟩
  · exact ⟨14,root3⟩
  · exact ⟨14,root4⟩
  · exact ⟨14,root5⟩
  · exact ⟨14,root6⟩
  · exact ⟨14,root7⟩
  · exact ⟨10,root8⟩
  · exact ⟨10,root9⟩
  · exact ⟨10,root10⟩
  · exact ⟨10,root11⟩
  · exact ⟨10,root12⟩
  · exact ⟨10,root13⟩
  · exact ⟨10,root14⟩
  · exact ⟨10,root15⟩
  · exact ⟨10,root16⟩
  · exact ⟨10,root17⟩
  · exact ⟨6,root18⟩
  · exact ⟨6,root19⟩
  · exact ⟨10,root20⟩
  · exact ⟨10,root21⟩
  · exact ⟨10,root22⟩
  · exact ⟨10,root23⟩
  · exact ⟨10,root24⟩
  · exact ⟨10,root25⟩
  · exact ⟨10,root26⟩
  · exact ⟨10,root27⟩
  · exact ⟨14,root28⟩
  · exact ⟨14,root29⟩
  · exact ⟨14,root30⟩
  · exact ⟨14,root31⟩
  · exact ⟨14,root32⟩
  · exact ⟨14,root33⟩
  · exact ⟨14,root34⟩
  · exact ⟨14,root35⟩

open scoped Classical
noncomputable section
variable {C : BinaryBasics.BinaryCode 73} {U : Submodule CodeArithmetic.F C}
    {ch : Binary73.Trunk51.Chart C U} {pos : Binary73.Trunk51.Position C U}

theorem reject_frame (heavy : Binary73.Heavy71) (p : Binary73.Trunk51.Parent C U)
    {x : Binary73.F3Refine93.Rows} {a b c : Fin 256}
    (W : Binary73.F4T1.Frame pos ch (Binary73.F3T4.rewrap x))
    (ext : Binary73.F3T3.Exterior W)
    (mem : Binary73.F2E2.readKey a b c x ∈ survivors)
    (hb : Binary73.F4T1.Holds (Binary73.F2E2.boxFor (Binary73.F2E2.readKey a b c x))
      (Binary73.F3T4.rewrap x)) : False := by
  obtain ⟨i,hi,cert⟩ := all_roots _ mem
  obtain ⟨s,hs⟩ := Binary73.F4T1.one_shape p W
  have safe := Binary73.F3T2.no_fail heavy p W ext hb s hs (2,i)
    (show (2 : Fin 8) ≠ 0 by decide)
  have eq : (Binary58.wt (W.word (2,i)).val : ℤ) = 56 := by
    rw [W.readW]
    exact hi
  rw [eq] at safe
  exact safe (cert s)

theorem excludes_leaf143 (heavy : Binary73.Heavy71) (cell : Binary73.Intrinsic.Cell C U 34)
    (pos : Binary73.Trunk51.Position C U) : ¬ Binary73.Trunk51.AtLeaf pos 1 4 3 := by
  intro leaf
  obtain ⟨ch,fam,s,h,w,G,idx,b,σ,picks,shape,st,_,_,bf,be,sk,data⟩ :=
    coverage143 heavy cell pos leaf
  have p := (Binary73.Trunk51.cell_iff.mp cell).1
  have frameData : Binary73.F2E2.Setup pos ch G b σ := ⟨st,bf,be,sk⟩
  exact reject_frame heavy p (Binary73.F2E2.makeFrame p frameData)
    (Binary73.F2E2.actual_exterior p frameData)
    (listed shape data checked) (actual_holds data)

end

#check Binary73.F1E4.checked
#check Binary73.F1E4.all_roots
#check Binary73.F1E4.reject_frame
#check Binary73.F1E4.excludes_leaf143

#print axioms Binary73.F1E4.checked
#print axioms Binary73.F1E4.all_roots
#print axioms Binary73.F1E4.reject_frame
#print axioms Binary73.F1E4.excludes_leaf143

end Binary73.F1E4
