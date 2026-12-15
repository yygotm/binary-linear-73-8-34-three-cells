import Binary73.E7One120
import Binary73.F2Check101
import Binary73.E7KeysB120

namespace Binary73.E7T1
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root84 : Binary73.E7T1.One q84 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root85 : Binary73.E7T1.One q85 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root86 : Binary73.E7T1.One q86 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root87 : Binary73.E7T1.One q87 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root88 : Binary73.E7T1.One q88 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root89 : Binary73.E7T1.One q89 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root90 : Binary73.E7T1.One q90 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root91 : Binary73.E7T1.One q91 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root92 : Binary73.E7T1.One q92 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root93 : Binary73.E7T1.One q93 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root94 : Binary73.E7T1.One q94 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root95 : Binary73.E7T1.One q95 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem pass7 (q : Binary73.F2E2.Key) (hq : q ∈ block7) : ∃ i, Binary73.E7T1.One q i := by
  simp only [block7,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨3,root84⟩
  · exact ⟨3,root85⟩
  · exact ⟨3,root86⟩
  · exact ⟨3,root87⟩
  · exact ⟨3,root88⟩
  · exact ⟨3,root89⟩
  · exact ⟨3,root90⟩
  · exact ⟨3,root91⟩
  · exact ⟨3,root92⟩
  · exact ⟨3,root93⟩
  · exact ⟨3,root94⟩
  · exact ⟨3,root95⟩

#check Binary73.E7T1.root84
#check Binary73.E7T1.root85
#check Binary73.E7T1.root86
#check Binary73.E7T1.root87
#check Binary73.E7T1.root88
#check Binary73.E7T1.root89
#check Binary73.E7T1.root90
#check Binary73.E7T1.root91
#check Binary73.E7T1.root92
#check Binary73.E7T1.root93
#check Binary73.E7T1.root94
#check Binary73.E7T1.root95
#check Binary73.E7T1.pass7

#print axioms Binary73.E7T1.root84
#print axioms Binary73.E7T1.root85
#print axioms Binary73.E7T1.root86
#print axioms Binary73.E7T1.root87
#print axioms Binary73.E7T1.root88
#print axioms Binary73.E7T1.root89
#print axioms Binary73.E7T1.root90
#print axioms Binary73.E7T1.root91
#print axioms Binary73.E7T1.root92
#print axioms Binary73.E7T1.root93
#print axioms Binary73.E7T1.root94
#print axioms Binary73.E7T1.root95
#print axioms Binary73.E7T1.pass7

end Binary73.E7T1
