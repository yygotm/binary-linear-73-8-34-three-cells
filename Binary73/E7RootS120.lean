import Binary73.E7One120
import Binary73.F2Check101
import Binary73.E7KeysD120

namespace Binary73.E7T1
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root216 : Binary73.E7T1.One q216 9 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root217 : Binary73.E7T1.One q217 9 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root218 : Binary73.E7T1.One q218 9 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root219 : Binary73.E7T1.One q219 9 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root220 : Binary73.E7T1.One q220 1 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root221 : Binary73.E7T1.One q221 1 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root222 : Binary73.E7T1.One q222 1 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root223 : Binary73.E7T1.One q223 1 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root224 : Binary73.E7T1.One q224 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root225 : Binary73.E7T1.One q225 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root226 : Binary73.E7T1.One q226 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root227 : Binary73.E7T1.One q227 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem pass18 (q : Binary73.F2E2.Key) (hq : q ∈ block18) : ∃ i, Binary73.E7T1.One q i := by
  simp only [block18,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨9,root216⟩
  · exact ⟨9,root217⟩
  · exact ⟨9,root218⟩
  · exact ⟨9,root219⟩
  · exact ⟨1,root220⟩
  · exact ⟨1,root221⟩
  · exact ⟨1,root222⟩
  · exact ⟨1,root223⟩
  · exact ⟨3,root224⟩
  · exact ⟨3,root225⟩
  · exact ⟨3,root226⟩
  · exact ⟨3,root227⟩

#check Binary73.E7T1.root216
#check Binary73.E7T1.root217
#check Binary73.E7T1.root218
#check Binary73.E7T1.root219
#check Binary73.E7T1.root220
#check Binary73.E7T1.root221
#check Binary73.E7T1.root222
#check Binary73.E7T1.root223
#check Binary73.E7T1.root224
#check Binary73.E7T1.root225
#check Binary73.E7T1.root226
#check Binary73.E7T1.root227
#check Binary73.E7T1.pass18

#print axioms Binary73.E7T1.root216
#print axioms Binary73.E7T1.root217
#print axioms Binary73.E7T1.root218
#print axioms Binary73.E7T1.root219
#print axioms Binary73.E7T1.root220
#print axioms Binary73.E7T1.root221
#print axioms Binary73.E7T1.root222
#print axioms Binary73.E7T1.root223
#print axioms Binary73.E7T1.root224
#print axioms Binary73.E7T1.root225
#print axioms Binary73.E7T1.root226
#print axioms Binary73.E7T1.root227
#print axioms Binary73.E7T1.pass18

end Binary73.E7T1
