import Binary73.E7One120
import Binary73.F2Check101
import Binary73.E7KeysA120

namespace Binary73.E7T1
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root0 : Binary73.E7T1.One q0 9 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root1 : Binary73.E7T1.One q1 9 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root2 : Binary73.E7T1.One q2 9 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root3 : Binary73.E7T1.One q3 9 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root4 : Binary73.E7T1.One q4 1 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root5 : Binary73.E7T1.One q5 1 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root6 : Binary73.E7T1.One q6 1 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root7 : Binary73.E7T1.One q7 1 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root8 : Binary73.E7T1.One q8 1 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root9 : Binary73.E7T1.One q9 1 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root10 : Binary73.E7T1.One q10 1 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root11 : Binary73.E7T1.One q11 1 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem pass0 (q : Binary73.F2E2.Key) (hq : q ∈ block0) : ∃ i, Binary73.E7T1.One q i := by
  simp only [block0,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨9,root0⟩
  · exact ⟨9,root1⟩
  · exact ⟨9,root2⟩
  · exact ⟨9,root3⟩
  · exact ⟨1,root4⟩
  · exact ⟨1,root5⟩
  · exact ⟨1,root6⟩
  · exact ⟨1,root7⟩
  · exact ⟨1,root8⟩
  · exact ⟨1,root9⟩
  · exact ⟨1,root10⟩
  · exact ⟨1,root11⟩

#check Binary73.E7T1.root0
#check Binary73.E7T1.root1
#check Binary73.E7T1.root2
#check Binary73.E7T1.root3
#check Binary73.E7T1.root4
#check Binary73.E7T1.root5
#check Binary73.E7T1.root6
#check Binary73.E7T1.root7
#check Binary73.E7T1.root8
#check Binary73.E7T1.root9
#check Binary73.E7T1.root10
#check Binary73.E7T1.root11
#check Binary73.E7T1.pass0

#print axioms Binary73.E7T1.root0
#print axioms Binary73.E7T1.root1
#print axioms Binary73.E7T1.root2
#print axioms Binary73.E7T1.root3
#print axioms Binary73.E7T1.root4
#print axioms Binary73.E7T1.root5
#print axioms Binary73.E7T1.root6
#print axioms Binary73.E7T1.root7
#print axioms Binary73.E7T1.root8
#print axioms Binary73.E7T1.root9
#print axioms Binary73.E7T1.root10
#print axioms Binary73.E7T1.root11
#print axioms Binary73.E7T1.pass0

end Binary73.E7T1
