import Binary73.E7One120
import Binary73.F2Check101
import Binary73.E7KeysC120

namespace Binary73.E7T1
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root168 : Binary73.E7T1.One q168 7 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root169 : Binary73.E7T1.One q169 7 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root170 : Binary73.E7T1.One q170 7 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root171 : Binary73.E7T1.One q171 7 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root172 : Binary73.E7T1.One q172 5 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root173 : Binary73.E7T1.One q173 5 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root174 : Binary73.E7T1.One q174 5 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root175 : Binary73.E7T1.One q175 5 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root176 : Binary73.E7T1.One q176 1 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root177 : Binary73.E7T1.One q177 1 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root178 : Binary73.E7T1.One q178 1 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root179 : Binary73.E7T1.One q179 1 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem pass14 (q : Binary73.F2E2.Key) (hq : q ∈ block14) : ∃ i, Binary73.E7T1.One q i := by
  simp only [block14,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨7,root168⟩
  · exact ⟨7,root169⟩
  · exact ⟨7,root170⟩
  · exact ⟨7,root171⟩
  · exact ⟨5,root172⟩
  · exact ⟨5,root173⟩
  · exact ⟨5,root174⟩
  · exact ⟨5,root175⟩
  · exact ⟨1,root176⟩
  · exact ⟨1,root177⟩
  · exact ⟨1,root178⟩
  · exact ⟨1,root179⟩

#check Binary73.E7T1.root168
#check Binary73.E7T1.root169
#check Binary73.E7T1.root170
#check Binary73.E7T1.root171
#check Binary73.E7T1.root172
#check Binary73.E7T1.root173
#check Binary73.E7T1.root174
#check Binary73.E7T1.root175
#check Binary73.E7T1.root176
#check Binary73.E7T1.root177
#check Binary73.E7T1.root178
#check Binary73.E7T1.root179
#check Binary73.E7T1.pass14

#print axioms Binary73.E7T1.root168
#print axioms Binary73.E7T1.root169
#print axioms Binary73.E7T1.root170
#print axioms Binary73.E7T1.root171
#print axioms Binary73.E7T1.root172
#print axioms Binary73.E7T1.root173
#print axioms Binary73.E7T1.root174
#print axioms Binary73.E7T1.root175
#print axioms Binary73.E7T1.root176
#print axioms Binary73.E7T1.root177
#print axioms Binary73.E7T1.root178
#print axioms Binary73.E7T1.root179
#print axioms Binary73.E7T1.pass14

end Binary73.E7T1
