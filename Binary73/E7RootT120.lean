import Binary73.E7One120
import Binary73.F2Check101
import Binary73.E7KeysD120

namespace Binary73.E7T1
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root228 : Binary73.E7T1.One q228 11 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root229 : Binary73.E7T1.One q229 11 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root230 : Binary73.E7T1.One q230 11 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root231 : Binary73.E7T1.One q231 11 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root232 : Binary73.E7T1.One q232 11 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root233 : Binary73.E7T1.One q233 11 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root234 : Binary73.E7T1.One q234 11 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root235 : Binary73.E7T1.One q235 11 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root236 : Binary73.E7T1.One q236 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root237 : Binary73.E7T1.One q237 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root238 : Binary73.E7T1.One q238 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root239 : Binary73.E7T1.One q239 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem pass19 (q : Binary73.F2E2.Key) (hq : q ∈ block19) : ∃ i, Binary73.E7T1.One q i := by
  simp only [block19,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨11,root228⟩
  · exact ⟨11,root229⟩
  · exact ⟨11,root230⟩
  · exact ⟨11,root231⟩
  · exact ⟨11,root232⟩
  · exact ⟨11,root233⟩
  · exact ⟨11,root234⟩
  · exact ⟨11,root235⟩
  · exact ⟨3,root236⟩
  · exact ⟨3,root237⟩
  · exact ⟨3,root238⟩
  · exact ⟨3,root239⟩

#check Binary73.E7T1.root228
#check Binary73.E7T1.root229
#check Binary73.E7T1.root230
#check Binary73.E7T1.root231
#check Binary73.E7T1.root232
#check Binary73.E7T1.root233
#check Binary73.E7T1.root234
#check Binary73.E7T1.root235
#check Binary73.E7T1.root236
#check Binary73.E7T1.root237
#check Binary73.E7T1.root238
#check Binary73.E7T1.root239
#check Binary73.E7T1.pass19

#print axioms Binary73.E7T1.root228
#print axioms Binary73.E7T1.root229
#print axioms Binary73.E7T1.root230
#print axioms Binary73.E7T1.root231
#print axioms Binary73.E7T1.root232
#print axioms Binary73.E7T1.root233
#print axioms Binary73.E7T1.root234
#print axioms Binary73.E7T1.root235
#print axioms Binary73.E7T1.root236
#print axioms Binary73.E7T1.root237
#print axioms Binary73.E7T1.root238
#print axioms Binary73.E7T1.root239
#print axioms Binary73.E7T1.pass19

end Binary73.E7T1
