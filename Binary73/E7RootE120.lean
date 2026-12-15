import Binary73.E7One120
import Binary73.F2Check101
import Binary73.E7KeysA120

namespace Binary73.E7T1
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root48 : Binary73.E7T1.One q48 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root49 : Binary73.E7T1.One q49 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root50 : Binary73.E7T1.One q50 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root51 : Binary73.E7T1.One q51 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root52 : Binary73.E7T1.One q52 15 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root53 : Binary73.E7T1.One q53 15 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root54 : Binary73.E7T1.One q54 15 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root55 : Binary73.E7T1.One q55 15 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root56 : Binary73.E7T1.One q56 13 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root57 : Binary73.E7T1.One q57 13 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root58 : Binary73.E7T1.One q58 13 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root59 : Binary73.E7T1.One q59 13 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem pass4 (q : Binary73.F2E2.Key) (hq : q ∈ block4) : ∃ i, Binary73.E7T1.One q i := by
  simp only [block4,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨3,root48⟩
  · exact ⟨3,root49⟩
  · exact ⟨3,root50⟩
  · exact ⟨3,root51⟩
  · exact ⟨15,root52⟩
  · exact ⟨15,root53⟩
  · exact ⟨15,root54⟩
  · exact ⟨15,root55⟩
  · exact ⟨13,root56⟩
  · exact ⟨13,root57⟩
  · exact ⟨13,root58⟩
  · exact ⟨13,root59⟩

#check Binary73.E7T1.root48
#check Binary73.E7T1.root49
#check Binary73.E7T1.root50
#check Binary73.E7T1.root51
#check Binary73.E7T1.root52
#check Binary73.E7T1.root53
#check Binary73.E7T1.root54
#check Binary73.E7T1.root55
#check Binary73.E7T1.root56
#check Binary73.E7T1.root57
#check Binary73.E7T1.root58
#check Binary73.E7T1.root59
#check Binary73.E7T1.pass4

#print axioms Binary73.E7T1.root48
#print axioms Binary73.E7T1.root49
#print axioms Binary73.E7T1.root50
#print axioms Binary73.E7T1.root51
#print axioms Binary73.E7T1.root52
#print axioms Binary73.E7T1.root53
#print axioms Binary73.E7T1.root54
#print axioms Binary73.E7T1.root55
#print axioms Binary73.E7T1.root56
#print axioms Binary73.E7T1.root57
#print axioms Binary73.E7T1.root58
#print axioms Binary73.E7T1.root59
#print axioms Binary73.E7T1.pass4

end Binary73.E7T1
