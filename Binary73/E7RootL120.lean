import Binary73.E7One120
import Binary73.F2Check101
import Binary73.E7KeysC120

namespace Binary73.E7T1
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root132 : Binary73.E7T1.One q132 11 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root133 : Binary73.E7T1.One q133 11 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root134 : Binary73.E7T1.One q134 11 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root135 : Binary73.E7T1.One q135 11 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root136 : Binary73.E7T1.One q136 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root137 : Binary73.E7T1.One q137 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root138 : Binary73.E7T1.One q138 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root139 : Binary73.E7T1.One q139 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root140 : Binary73.E7T1.One q140 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root141 : Binary73.E7T1.One q141 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root142 : Binary73.E7T1.One q142 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root143 : Binary73.E7T1.One q143 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem pass11 (q : Binary73.F2E2.Key) (hq : q ∈ block11) : ∃ i, Binary73.E7T1.One q i := by
  simp only [block11,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨11,root132⟩
  · exact ⟨11,root133⟩
  · exact ⟨11,root134⟩
  · exact ⟨11,root135⟩
  · exact ⟨3,root136⟩
  · exact ⟨3,root137⟩
  · exact ⟨3,root138⟩
  · exact ⟨3,root139⟩
  · exact ⟨3,root140⟩
  · exact ⟨3,root141⟩
  · exact ⟨3,root142⟩
  · exact ⟨3,root143⟩

#check Binary73.E7T1.root132
#check Binary73.E7T1.root133
#check Binary73.E7T1.root134
#check Binary73.E7T1.root135
#check Binary73.E7T1.root136
#check Binary73.E7T1.root137
#check Binary73.E7T1.root138
#check Binary73.E7T1.root139
#check Binary73.E7T1.root140
#check Binary73.E7T1.root141
#check Binary73.E7T1.root142
#check Binary73.E7T1.root143
#check Binary73.E7T1.pass11

#print axioms Binary73.E7T1.root132
#print axioms Binary73.E7T1.root133
#print axioms Binary73.E7T1.root134
#print axioms Binary73.E7T1.root135
#print axioms Binary73.E7T1.root136
#print axioms Binary73.E7T1.root137
#print axioms Binary73.E7T1.root138
#print axioms Binary73.E7T1.root139
#print axioms Binary73.E7T1.root140
#print axioms Binary73.E7T1.root141
#print axioms Binary73.E7T1.root142
#print axioms Binary73.E7T1.root143
#print axioms Binary73.E7T1.pass11

end Binary73.E7T1
