import Binary73.E5Test118
import Binary73.F2Check101
import Binary73.F4Frame89
import Binary73.E5KeysB118

namespace Binary73.E5T3
set_option maxHeartbeats 40000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root4 : Binary73.F4T1.weightAt 2 q4.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q4 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem root5 : Binary73.F4T1.weightAt 2 q5.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q5 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem root7 : Binary73.F4T1.weightAt 2 q7.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q7 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem root8 : Binary73.F4T1.weightAt 2 q8.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q8 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem pass8 (q : Binary73.F2E2.Key) (hq : q ∈ block8) : Binary73.E5T3.Pass q := by
  simp only [block8,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact ⟨3,(root4).1,Or.inr (root4).2⟩
  · exact ⟨3,(root5).1,Or.inr (root5).2⟩
  · exact ⟨3,(root7).1,Or.inr (root7).2⟩
  · exact ⟨3,(root8).1,Or.inr (root8).2⟩

#check Binary73.E5T3.root4
#check Binary73.E5T3.root5
#check Binary73.E5T3.root7
#check Binary73.E5T3.root8
#check Binary73.E5T3.pass8

#print axioms Binary73.E5T3.root4
#print axioms Binary73.E5T3.root5
#print axioms Binary73.E5T3.root7
#print axioms Binary73.E5T3.root8
#print axioms Binary73.E5T3.pass8

end Binary73.E5T3
