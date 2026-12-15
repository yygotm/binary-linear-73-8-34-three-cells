import Binary73.E7One120
import Binary73.F2Check101
import Binary73.E7KeysD120

namespace Binary73.E7T1
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root192 : Binary73.E7T1.One q192 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root193 : Binary73.E7T1.One q193 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root194 : Binary73.E7T1.One q194 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root195 : Binary73.E7T1.One q195 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root196 : Binary73.E7T1.One q196 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root197 : Binary73.E7T1.One q197 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root198 : Binary73.E7T1.One q198 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root199 : Binary73.E7T1.One q199 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root200 : Binary73.E7T1.One q200 15 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root201 : Binary73.E7T1.One q201 15 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root202 : Binary73.E7T1.One q202 15 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root203 : Binary73.E7T1.One q203 15 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem pass16 (q : Binary73.F2E2.Key) (hq : q ∈ block16) : ∃ i, Binary73.E7T1.One q i := by
  simp only [block16,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨3,root192⟩
  · exact ⟨3,root193⟩
  · exact ⟨3,root194⟩
  · exact ⟨3,root195⟩
  · exact ⟨3,root196⟩
  · exact ⟨3,root197⟩
  · exact ⟨3,root198⟩
  · exact ⟨3,root199⟩
  · exact ⟨15,root200⟩
  · exact ⟨15,root201⟩
  · exact ⟨15,root202⟩
  · exact ⟨15,root203⟩

#check Binary73.E7T1.root192
#check Binary73.E7T1.root193
#check Binary73.E7T1.root194
#check Binary73.E7T1.root195
#check Binary73.E7T1.root196
#check Binary73.E7T1.root197
#check Binary73.E7T1.root198
#check Binary73.E7T1.root199
#check Binary73.E7T1.root200
#check Binary73.E7T1.root201
#check Binary73.E7T1.root202
#check Binary73.E7T1.root203
#check Binary73.E7T1.pass16

#print axioms Binary73.E7T1.root192
#print axioms Binary73.E7T1.root193
#print axioms Binary73.E7T1.root194
#print axioms Binary73.E7T1.root195
#print axioms Binary73.E7T1.root196
#print axioms Binary73.E7T1.root197
#print axioms Binary73.E7T1.root198
#print axioms Binary73.E7T1.root199
#print axioms Binary73.E7T1.root200
#print axioms Binary73.E7T1.root201
#print axioms Binary73.E7T1.root202
#print axioms Binary73.E7T1.root203
#print axioms Binary73.E7T1.pass16

end Binary73.E7T1
