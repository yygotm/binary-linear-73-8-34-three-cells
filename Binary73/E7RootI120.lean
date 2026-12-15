import Binary73.E7One120
import Binary73.F2Check101
import Binary73.E7KeysB120

namespace Binary73.E7T1
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root96 : Binary73.E7T1.One q96 15 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root97 : Binary73.E7T1.One q97 15 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root98 : Binary73.E7T1.One q98 15 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root99 : Binary73.E7T1.One q99 15 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root100 : Binary73.E7T1.One q100 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root101 : Binary73.E7T1.One q101 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root102 : Binary73.E7T1.One q102 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root103 : Binary73.E7T1.One q103 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root104 : Binary73.E7T1.One q104 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root105 : Binary73.E7T1.One q105 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root106 : Binary73.E7T1.One q106 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root107 : Binary73.E7T1.One q107 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem pass8 (q : Binary73.F2E2.Key) (hq : q ∈ block8) : ∃ i, Binary73.E7T1.One q i := by
  simp only [block8,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨15,root96⟩
  · exact ⟨15,root97⟩
  · exact ⟨15,root98⟩
  · exact ⟨15,root99⟩
  · exact ⟨3,root100⟩
  · exact ⟨3,root101⟩
  · exact ⟨3,root102⟩
  · exact ⟨3,root103⟩
  · exact ⟨3,root104⟩
  · exact ⟨3,root105⟩
  · exact ⟨3,root106⟩
  · exact ⟨3,root107⟩

#check Binary73.E7T1.root96
#check Binary73.E7T1.root97
#check Binary73.E7T1.root98
#check Binary73.E7T1.root99
#check Binary73.E7T1.root100
#check Binary73.E7T1.root101
#check Binary73.E7T1.root102
#check Binary73.E7T1.root103
#check Binary73.E7T1.root104
#check Binary73.E7T1.root105
#check Binary73.E7T1.root106
#check Binary73.E7T1.root107
#check Binary73.E7T1.pass8

#print axioms Binary73.E7T1.root96
#print axioms Binary73.E7T1.root97
#print axioms Binary73.E7T1.root98
#print axioms Binary73.E7T1.root99
#print axioms Binary73.E7T1.root100
#print axioms Binary73.E7T1.root101
#print axioms Binary73.E7T1.root102
#print axioms Binary73.E7T1.root103
#print axioms Binary73.E7T1.root104
#print axioms Binary73.E7T1.root105
#print axioms Binary73.E7T1.root106
#print axioms Binary73.E7T1.root107
#print axioms Binary73.E7T1.pass8

end Binary73.E7T1
