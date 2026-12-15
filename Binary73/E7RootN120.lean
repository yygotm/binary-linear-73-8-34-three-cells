import Binary73.E7One120
import Binary73.F2Check101
import Binary73.E7KeysC120

namespace Binary73.E7T1
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root156 : Binary73.E7T1.One q156 1 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root157 : Binary73.E7T1.One q157 1 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root158 : Binary73.E7T1.One q158 1 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root159 : Binary73.E7T1.One q159 1 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root160 : Binary73.E7T1.One q160 1 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root161 : Binary73.E7T1.One q161 1 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root162 : Binary73.E7T1.One q162 1 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root163 : Binary73.E7T1.One q163 1 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root164 : Binary73.E7T1.One q164 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root165 : Binary73.E7T1.One q165 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root166 : Binary73.E7T1.One q166 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root167 : Binary73.E7T1.One q167 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem pass13 (q : Binary73.F2E2.Key) (hq : q ∈ block13) : ∃ i, Binary73.E7T1.One q i := by
  simp only [block13,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨1,root156⟩
  · exact ⟨1,root157⟩
  · exact ⟨1,root158⟩
  · exact ⟨1,root159⟩
  · exact ⟨1,root160⟩
  · exact ⟨1,root161⟩
  · exact ⟨1,root162⟩
  · exact ⟨1,root163⟩
  · exact ⟨3,root164⟩
  · exact ⟨3,root165⟩
  · exact ⟨3,root166⟩
  · exact ⟨3,root167⟩

#check Binary73.E7T1.root156
#check Binary73.E7T1.root157
#check Binary73.E7T1.root158
#check Binary73.E7T1.root159
#check Binary73.E7T1.root160
#check Binary73.E7T1.root161
#check Binary73.E7T1.root162
#check Binary73.E7T1.root163
#check Binary73.E7T1.root164
#check Binary73.E7T1.root165
#check Binary73.E7T1.root166
#check Binary73.E7T1.root167
#check Binary73.E7T1.pass13

#print axioms Binary73.E7T1.root156
#print axioms Binary73.E7T1.root157
#print axioms Binary73.E7T1.root158
#print axioms Binary73.E7T1.root159
#print axioms Binary73.E7T1.root160
#print axioms Binary73.E7T1.root161
#print axioms Binary73.E7T1.root162
#print axioms Binary73.E7T1.root163
#print axioms Binary73.E7T1.root164
#print axioms Binary73.E7T1.root165
#print axioms Binary73.E7T1.root166
#print axioms Binary73.E7T1.root167
#print axioms Binary73.E7T1.pass13

end Binary73.E7T1
