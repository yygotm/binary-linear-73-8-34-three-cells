import Binary73.E7One120
import Binary73.F2Check101
import Binary73.E7KeysB120

namespace Binary73.E7T1
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root72 : Binary73.E7T1.One q72 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root73 : Binary73.E7T1.One q73 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root74 : Binary73.E7T1.One q74 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root75 : Binary73.E7T1.One q75 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root76 : Binary73.E7T1.One q76 15 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root77 : Binary73.E7T1.One q77 15 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root78 : Binary73.E7T1.One q78 15 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root79 : Binary73.E7T1.One q79 15 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root80 : Binary73.E7T1.One q80 15 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root81 : Binary73.E7T1.One q81 15 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root82 : Binary73.E7T1.One q82 15 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root83 : Binary73.E7T1.One q83 15 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem pass6 (q : Binary73.F2E2.Key) (hq : q ∈ block6) : ∃ i, Binary73.E7T1.One q i := by
  simp only [block6,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨3,root72⟩
  · exact ⟨3,root73⟩
  · exact ⟨3,root74⟩
  · exact ⟨3,root75⟩
  · exact ⟨15,root76⟩
  · exact ⟨15,root77⟩
  · exact ⟨15,root78⟩
  · exact ⟨15,root79⟩
  · exact ⟨15,root80⟩
  · exact ⟨15,root81⟩
  · exact ⟨15,root82⟩
  · exact ⟨15,root83⟩

#check Binary73.E7T1.root72
#check Binary73.E7T1.root73
#check Binary73.E7T1.root74
#check Binary73.E7T1.root75
#check Binary73.E7T1.root76
#check Binary73.E7T1.root77
#check Binary73.E7T1.root78
#check Binary73.E7T1.root79
#check Binary73.E7T1.root80
#check Binary73.E7T1.root81
#check Binary73.E7T1.root82
#check Binary73.E7T1.root83
#check Binary73.E7T1.pass6

#print axioms Binary73.E7T1.root72
#print axioms Binary73.E7T1.root73
#print axioms Binary73.E7T1.root74
#print axioms Binary73.E7T1.root75
#print axioms Binary73.E7T1.root76
#print axioms Binary73.E7T1.root77
#print axioms Binary73.E7T1.root78
#print axioms Binary73.E7T1.root79
#print axioms Binary73.E7T1.root80
#print axioms Binary73.E7T1.root81
#print axioms Binary73.E7T1.root82
#print axioms Binary73.E7T1.root83
#print axioms Binary73.E7T1.pass6

end Binary73.E7T1
