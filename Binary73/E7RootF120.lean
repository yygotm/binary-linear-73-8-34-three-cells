import Binary73.E7One120
import Binary73.F2Check101
import Binary73.E7KeysB120

namespace Binary73.E7T1
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root60 : Binary73.E7T1.One q60 1 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root61 : Binary73.E7T1.One q61 1 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root62 : Binary73.E7T1.One q62 1 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root63 : Binary73.E7T1.One q63 1 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root64 : Binary73.E7T1.One q64 15 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root65 : Binary73.E7T1.One q65 15 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root66 : Binary73.E7T1.One q66 15 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root67 : Binary73.E7T1.One q67 15 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root68 : Binary73.E7T1.One q68 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root69 : Binary73.E7T1.One q69 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root70 : Binary73.E7T1.One q70 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root71 : Binary73.E7T1.One q71 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem pass5 (q : Binary73.F2E2.Key) (hq : q ∈ block5) : ∃ i, Binary73.E7T1.One q i := by
  simp only [block5,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨1,root60⟩
  · exact ⟨1,root61⟩
  · exact ⟨1,root62⟩
  · exact ⟨1,root63⟩
  · exact ⟨15,root64⟩
  · exact ⟨15,root65⟩
  · exact ⟨15,root66⟩
  · exact ⟨15,root67⟩
  · exact ⟨3,root68⟩
  · exact ⟨3,root69⟩
  · exact ⟨3,root70⟩
  · exact ⟨3,root71⟩

#check Binary73.E7T1.root60
#check Binary73.E7T1.root61
#check Binary73.E7T1.root62
#check Binary73.E7T1.root63
#check Binary73.E7T1.root64
#check Binary73.E7T1.root65
#check Binary73.E7T1.root66
#check Binary73.E7T1.root67
#check Binary73.E7T1.root68
#check Binary73.E7T1.root69
#check Binary73.E7T1.root70
#check Binary73.E7T1.root71
#check Binary73.E7T1.pass5

#print axioms Binary73.E7T1.root60
#print axioms Binary73.E7T1.root61
#print axioms Binary73.E7T1.root62
#print axioms Binary73.E7T1.root63
#print axioms Binary73.E7T1.root64
#print axioms Binary73.E7T1.root65
#print axioms Binary73.E7T1.root66
#print axioms Binary73.E7T1.root67
#print axioms Binary73.E7T1.root68
#print axioms Binary73.E7T1.root69
#print axioms Binary73.E7T1.root70
#print axioms Binary73.E7T1.root71
#print axioms Binary73.E7T1.pass5

end Binary73.E7T1
