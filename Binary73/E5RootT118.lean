import Binary73.E5Test118
import Binary73.F2Check101
import Binary73.F4Frame89
import Binary73.E5KeysD118

namespace Binary73.E5T3
set_option maxHeartbeats 40000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root114 : Binary73.F4T1.weightAt 2 q114.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q114 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem root115 : Binary73.F4T1.weightAt 2 q115.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q115 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem root117 : Binary73.F4T1.weightAt 2 q117.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q117 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem root118 : Binary73.F4T1.weightAt 2 q118.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q118 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem pass19 (q : Binary73.F2E2.Key) (hq : q ∈ block19) : Binary73.E5T3.Pass q := by
  simp only [block19,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact ⟨3,(root114).1,Or.inr (root114).2⟩
  · exact ⟨3,(root115).1,Or.inr (root115).2⟩
  · exact ⟨3,(root117).1,Or.inr (root117).2⟩
  · exact ⟨3,(root118).1,Or.inr (root118).2⟩

#check Binary73.E5T3.root114
#check Binary73.E5T3.root115
#check Binary73.E5T3.root117
#check Binary73.E5T3.root118
#check Binary73.E5T3.pass19

#print axioms Binary73.E5T3.root114
#print axioms Binary73.E5T3.root115
#print axioms Binary73.E5T3.root117
#print axioms Binary73.E5T3.root118
#print axioms Binary73.E5T3.pass19

end Binary73.E5T3
