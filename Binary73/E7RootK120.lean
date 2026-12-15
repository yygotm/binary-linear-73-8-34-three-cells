import Binary73.E7One120
import Binary73.F2Check101
import Binary73.E7KeysC120

namespace Binary73.E7T1
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root120 : Binary73.E7T1.One q120 7 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root121 : Binary73.E7T1.One q121 7 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root122 : Binary73.E7T1.One q122 7 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root123 : Binary73.E7T1.One q123 7 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root124 : Binary73.E7T1.One q124 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root125 : Binary73.E7T1.One q125 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root126 : Binary73.E7T1.One q126 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root127 : Binary73.E7T1.One q127 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root128 : Binary73.E7T1.One q128 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root129 : Binary73.E7T1.One q129 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root130 : Binary73.E7T1.One q130 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root131 : Binary73.E7T1.One q131 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem pass10 (q : Binary73.F2E2.Key) (hq : q ∈ block10) : ∃ i, Binary73.E7T1.One q i := by
  simp only [block10,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨7,root120⟩
  · exact ⟨7,root121⟩
  · exact ⟨7,root122⟩
  · exact ⟨7,root123⟩
  · exact ⟨3,root124⟩
  · exact ⟨3,root125⟩
  · exact ⟨3,root126⟩
  · exact ⟨3,root127⟩
  · exact ⟨3,root128⟩
  · exact ⟨3,root129⟩
  · exact ⟨3,root130⟩
  · exact ⟨3,root131⟩

#check Binary73.E7T1.root120
#check Binary73.E7T1.root121
#check Binary73.E7T1.root122
#check Binary73.E7T1.root123
#check Binary73.E7T1.root124
#check Binary73.E7T1.root125
#check Binary73.E7T1.root126
#check Binary73.E7T1.root127
#check Binary73.E7T1.root128
#check Binary73.E7T1.root129
#check Binary73.E7T1.root130
#check Binary73.E7T1.root131
#check Binary73.E7T1.pass10

#print axioms Binary73.E7T1.root120
#print axioms Binary73.E7T1.root121
#print axioms Binary73.E7T1.root122
#print axioms Binary73.E7T1.root123
#print axioms Binary73.E7T1.root124
#print axioms Binary73.E7T1.root125
#print axioms Binary73.E7T1.root126
#print axioms Binary73.E7T1.root127
#print axioms Binary73.E7T1.root128
#print axioms Binary73.E7T1.root129
#print axioms Binary73.E7T1.root130
#print axioms Binary73.E7T1.root131
#print axioms Binary73.E7T1.pass10

end Binary73.E7T1
