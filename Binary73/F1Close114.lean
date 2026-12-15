import BinaryBasics.Basic
import CodeArithmetic.Weight
import Binary73.Types
import Binary73.Intrinsic
import Binary73.Parent51
import Binary73.Position51
import Binary73.Quintets51
import Binary73.Chart51
import Binary73.F1Book114
import Binary73.F1Chart114
import Binary73.F1Check114
import Binary73.F1ETable114
import Binary73.F1Tables113
import Binary73.F1Test114
import Binary73.F2Check101
import Binary73.F2Frame101
import Binary73.F2Roots101
import Binary73.F2Roots102
import Binary73.F3Refine93
import Binary73.F3Frame94
import Binary73.F3Inner95
import Binary73.F3Cut96
import Binary73.F4Frame89
import Binary73.F4Bounds89
import Binary73.F4Rad89
import Binary73.F1ScanA114
import Binary73.F1ScanB114
import Binary73.F1ScanC114
import Binary73.F1ScanD114
import Binary73.F1ScanE114
import Binary73.F1ScanF114
import Binary73.F1ScanG114
import Binary73.F1ScanH114
import Binary73.F1ScanI114
import Binary73.F1ScanJ114
import Binary73.F1ScanK114
import Binary73.F1ScanL114
import Binary73.F1ScanM114
import Binary73.F1ScanN114
import Binary73.F1ScanO114
import Binary73.F1ScanP114
import Binary73.F1ScanQ114
import Binary73.F1RootA114
import Binary73.F1RootB114
import Binary73.F1RootC114
import Binary73.F1RootD114

namespace Binary73.F1E3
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
    ∃ i j : Fin 16, ∀ s : Fin 7, test q i j s = true := by
  simp only [survivors,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨1,2,root0⟩
  · exact ⟨1,2,root1⟩
  · exact ⟨1,2,root2⟩
  · exact ⟨1,2,root3⟩
  · exact ⟨1,2,root4⟩
  · exact ⟨1,2,root5⟩
  · exact ⟨3,0,root6⟩
  · exact ⟨3,0,root7⟩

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
  obtain ⟨i,j,cert⟩ := all_roots _ mem
  obtain ⟨s,hs⟩ := Binary73.F4T1.one_shape p W
  have bad := cert s
  unfold test at bad
  split_ifs at bad
  · have safe := Binary73.F3T2.no_fail heavy p W ext hb s hs (1,j)
      (show (1 : Fin 8) ≠ 0 by decide)
    rw [W.readW] at safe
    exact safe bad
  · have safe := Binary73.F3T2.no_fail heavy p W ext hb s hs (2,i)
      (show (2 : Fin 8) ≠ 0 by decide)
    rw [W.readW] at safe
    exact safe bad

theorem excludes_leaf134 (heavy : Binary73.Heavy71) (cell : Binary73.Intrinsic.Cell C U 34)
    (pos : Binary73.Trunk51.Position C U) : ¬ Binary73.Trunk51.AtLeaf pos 1 3 4 := by
  intro leaf
  obtain ⟨ch,fam,s,h,w,G,idx,b,σ,picks,shape,st,_,_,bf,be,sk,data⟩ :=
    coverage134 heavy cell pos leaf
  have p := (Binary73.Trunk51.cell_iff.mp cell).1
  have frameData : Binary73.F2E2.Setup pos ch G b σ := ⟨st,bf,be,sk⟩
  exact reject_frame heavy p (Binary73.F2E2.makeFrame p frameData)
    (Binary73.F2E2.actual_exterior p frameData)
    (listed shape data checked) (Binary73.F2E3.actual_holds data)

end

#check Binary73.F1E3.checked
#check Binary73.F1E3.all_roots
#check Binary73.F1E3.reject_frame
#check Binary73.F1E3.excludes_leaf134

#print axioms Binary73.F1E3.checked
#print axioms Binary73.F1E3.all_roots
#print axioms Binary73.F1E3.reject_frame
#print axioms Binary73.F1E3.excludes_leaf134

end Binary73.F1E3
