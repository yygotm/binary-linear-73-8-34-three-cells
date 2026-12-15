import Binary73.E7One120
import Binary73.F2Check101
import Binary73.E7KeysD120

namespace Binary73.E7T1
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root180 : Binary73.E7T1.One q180 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root181 : Binary73.E7T1.One q181 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root182 : Binary73.E7T1.One q182 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root183 : Binary73.E7T1.One q183 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root184 : Binary73.E7T1.One q184 7 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root185 : Binary73.E7T1.One q185 7 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root186 : Binary73.E7T1.One q186 7 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root187 : Binary73.E7T1.One q187 7 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root188 : Binary73.E7T1.One q188 7 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root189 : Binary73.E7T1.One q189 7 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root190 : Binary73.E7T1.One q190 7 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root191 : Binary73.E7T1.One q191 7 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem pass15 (q : Binary73.F2E2.Key) (hq : q ∈ block15) : ∃ i, Binary73.E7T1.One q i := by
  simp only [block15,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨3,root180⟩
  · exact ⟨3,root181⟩
  · exact ⟨3,root182⟩
  · exact ⟨3,root183⟩
  · exact ⟨7,root184⟩
  · exact ⟨7,root185⟩
  · exact ⟨7,root186⟩
  · exact ⟨7,root187⟩
  · exact ⟨7,root188⟩
  · exact ⟨7,root189⟩
  · exact ⟨7,root190⟩
  · exact ⟨7,root191⟩

#check Binary73.E7T1.root180
#check Binary73.E7T1.root181
#check Binary73.E7T1.root182
#check Binary73.E7T1.root183
#check Binary73.E7T1.root184
#check Binary73.E7T1.root185
#check Binary73.E7T1.root186
#check Binary73.E7T1.root187
#check Binary73.E7T1.root188
#check Binary73.E7T1.root189
#check Binary73.E7T1.root190
#check Binary73.E7T1.root191
#check Binary73.E7T1.pass15

#print axioms Binary73.E7T1.root180
#print axioms Binary73.E7T1.root181
#print axioms Binary73.E7T1.root182
#print axioms Binary73.E7T1.root183
#print axioms Binary73.E7T1.root184
#print axioms Binary73.E7T1.root185
#print axioms Binary73.E7T1.root186
#print axioms Binary73.E7T1.root187
#print axioms Binary73.E7T1.root188
#print axioms Binary73.E7T1.root189
#print axioms Binary73.E7T1.root190
#print axioms Binary73.E7T1.root191
#print axioms Binary73.E7T1.pass15

end Binary73.E7T1
