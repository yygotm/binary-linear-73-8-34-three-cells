import Binary73.E7One120
import Binary73.F2Check101
import Binary73.E7KeysD120

namespace Binary73.E7T1
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root204 : Binary73.E7T1.One q204 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root205 : Binary73.E7T1.One q205 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root206 : Binary73.E7T1.One q206 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root207 : Binary73.E7T1.One q207 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root208 : Binary73.E7T1.One q208 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root209 : Binary73.E7T1.One q209 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root210 : Binary73.E7T1.One q210 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root211 : Binary73.E7T1.One q211 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root212 : Binary73.E7T1.One q212 11 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root213 : Binary73.E7T1.One q213 11 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root214 : Binary73.E7T1.One q214 11 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root215 : Binary73.E7T1.One q215 11 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem pass17 (q : Binary73.F2E2.Key) (hq : q ∈ block17) : ∃ i, Binary73.E7T1.One q i := by
  simp only [block17,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨3,root204⟩
  · exact ⟨3,root205⟩
  · exact ⟨3,root206⟩
  · exact ⟨3,root207⟩
  · exact ⟨3,root208⟩
  · exact ⟨3,root209⟩
  · exact ⟨3,root210⟩
  · exact ⟨3,root211⟩
  · exact ⟨11,root212⟩
  · exact ⟨11,root213⟩
  · exact ⟨11,root214⟩
  · exact ⟨11,root215⟩

#check Binary73.E7T1.root204
#check Binary73.E7T1.root205
#check Binary73.E7T1.root206
#check Binary73.E7T1.root207
#check Binary73.E7T1.root208
#check Binary73.E7T1.root209
#check Binary73.E7T1.root210
#check Binary73.E7T1.root211
#check Binary73.E7T1.root212
#check Binary73.E7T1.root213
#check Binary73.E7T1.root214
#check Binary73.E7T1.root215
#check Binary73.E7T1.pass17

#print axioms Binary73.E7T1.root204
#print axioms Binary73.E7T1.root205
#print axioms Binary73.E7T1.root206
#print axioms Binary73.E7T1.root207
#print axioms Binary73.E7T1.root208
#print axioms Binary73.E7T1.root209
#print axioms Binary73.E7T1.root210
#print axioms Binary73.E7T1.root211
#print axioms Binary73.E7T1.root212
#print axioms Binary73.E7T1.root213
#print axioms Binary73.E7T1.root214
#print axioms Binary73.E7T1.root215
#print axioms Binary73.E7T1.pass17

end Binary73.E7T1
