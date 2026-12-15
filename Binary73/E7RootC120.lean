import Binary73.E7One120
import Binary73.F2Check101
import Binary73.E7KeysA120

namespace Binary73.E7T1
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root24 : Binary73.E7T1.One q24 11 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root25 : Binary73.E7T1.One q25 11 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root26 : Binary73.E7T1.One q26 11 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root27 : Binary73.E7T1.One q27 11 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root28 : Binary73.E7T1.One q28 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root29 : Binary73.E7T1.One q29 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root30 : Binary73.E7T1.One q30 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root31 : Binary73.E7T1.One q31 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root32 : Binary73.E7T1.One q32 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root33 : Binary73.E7T1.One q33 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root34 : Binary73.E7T1.One q34 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root35 : Binary73.E7T1.One q35 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem pass2 (q : Binary73.F2E2.Key) (hq : q ∈ block2) : ∃ i, Binary73.E7T1.One q i := by
  simp only [block2,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨11,root24⟩
  · exact ⟨11,root25⟩
  · exact ⟨11,root26⟩
  · exact ⟨11,root27⟩
  · exact ⟨3,root28⟩
  · exact ⟨3,root29⟩
  · exact ⟨3,root30⟩
  · exact ⟨3,root31⟩
  · exact ⟨3,root32⟩
  · exact ⟨3,root33⟩
  · exact ⟨3,root34⟩
  · exact ⟨3,root35⟩

#check Binary73.E7T1.root24
#check Binary73.E7T1.root25
#check Binary73.E7T1.root26
#check Binary73.E7T1.root27
#check Binary73.E7T1.root28
#check Binary73.E7T1.root29
#check Binary73.E7T1.root30
#check Binary73.E7T1.root31
#check Binary73.E7T1.root32
#check Binary73.E7T1.root33
#check Binary73.E7T1.root34
#check Binary73.E7T1.root35
#check Binary73.E7T1.pass2

#print axioms Binary73.E7T1.root24
#print axioms Binary73.E7T1.root25
#print axioms Binary73.E7T1.root26
#print axioms Binary73.E7T1.root27
#print axioms Binary73.E7T1.root28
#print axioms Binary73.E7T1.root29
#print axioms Binary73.E7T1.root30
#print axioms Binary73.E7T1.root31
#print axioms Binary73.E7T1.root32
#print axioms Binary73.E7T1.root33
#print axioms Binary73.E7T1.root34
#print axioms Binary73.E7T1.root35
#print axioms Binary73.E7T1.pass2

end Binary73.E7T1
