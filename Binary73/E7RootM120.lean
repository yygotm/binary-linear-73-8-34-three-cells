import Binary73.E7One120
import Binary73.F2Check101
import Binary73.E7KeysC120

namespace Binary73.E7T1
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root144 : Binary73.E7T1.One q144 7 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root145 : Binary73.E7T1.One q145 7 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root146 : Binary73.E7T1.One q146 7 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root147 : Binary73.E7T1.One q147 7 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root148 : Binary73.E7T1.One q148 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root149 : Binary73.E7T1.One q149 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root150 : Binary73.E7T1.One q150 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root151 : Binary73.E7T1.One q151 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root152 : Binary73.E7T1.One q152 13 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root153 : Binary73.E7T1.One q153 13 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root154 : Binary73.E7T1.One q154 13 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root155 : Binary73.E7T1.One q155 13 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem pass12 (q : Binary73.F2E2.Key) (hq : q ∈ block12) : ∃ i, Binary73.E7T1.One q i := by
  simp only [block12,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨7,root144⟩
  · exact ⟨7,root145⟩
  · exact ⟨7,root146⟩
  · exact ⟨7,root147⟩
  · exact ⟨3,root148⟩
  · exact ⟨3,root149⟩
  · exact ⟨3,root150⟩
  · exact ⟨3,root151⟩
  · exact ⟨13,root152⟩
  · exact ⟨13,root153⟩
  · exact ⟨13,root154⟩
  · exact ⟨13,root155⟩

#check Binary73.E7T1.root144
#check Binary73.E7T1.root145
#check Binary73.E7T1.root146
#check Binary73.E7T1.root147
#check Binary73.E7T1.root148
#check Binary73.E7T1.root149
#check Binary73.E7T1.root150
#check Binary73.E7T1.root151
#check Binary73.E7T1.root152
#check Binary73.E7T1.root153
#check Binary73.E7T1.root154
#check Binary73.E7T1.root155
#check Binary73.E7T1.pass12

#print axioms Binary73.E7T1.root144
#print axioms Binary73.E7T1.root145
#print axioms Binary73.E7T1.root146
#print axioms Binary73.E7T1.root147
#print axioms Binary73.E7T1.root148
#print axioms Binary73.E7T1.root149
#print axioms Binary73.E7T1.root150
#print axioms Binary73.E7T1.root151
#print axioms Binary73.E7T1.root152
#print axioms Binary73.E7T1.root153
#print axioms Binary73.E7T1.root154
#print axioms Binary73.E7T1.root155
#print axioms Binary73.E7T1.pass12

end Binary73.E7T1
