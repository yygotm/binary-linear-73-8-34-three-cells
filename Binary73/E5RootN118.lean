import Binary73.E5Test118
import Binary73.F2Check101
import Binary73.F4Frame89
import Binary73.E5KeysC118

namespace Binary73.E5T3
set_option maxHeartbeats 40000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root58 : Binary73.F4T1.weightAt 2 q58.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q58 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem root59 : Binary73.F4T1.weightAt 2 q59.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q59 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem root61 : Binary73.F4T1.weightAt 2 q61.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q61 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem root62 : Binary73.F4T1.weightAt 2 q62.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q62 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem pass13 (q : Binary73.F2E2.Key) (hq : q ∈ block13) : Binary73.E5T3.Pass q := by
  simp only [block13,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact ⟨3,(root58).1,Or.inr (root58).2⟩
  · exact ⟨3,(root59).1,Or.inr (root59).2⟩
  · exact ⟨3,(root61).1,Or.inr (root61).2⟩
  · exact ⟨3,(root62).1,Or.inr (root62).2⟩

#check Binary73.E5T3.root58
#check Binary73.E5T3.root59
#check Binary73.E5T3.root61
#check Binary73.E5T3.root62
#check Binary73.E5T3.pass13

#print axioms Binary73.E5T3.root58
#print axioms Binary73.E5T3.root59
#print axioms Binary73.E5T3.root61
#print axioms Binary73.E5T3.root62
#print axioms Binary73.E5T3.pass13

end Binary73.E5T3
