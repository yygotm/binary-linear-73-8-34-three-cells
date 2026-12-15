import Binary73.E5Test118
import Binary73.F2Check101
import Binary73.F4Frame89
import Binary73.E5KeysC118

namespace Binary73.E5T3
set_option maxHeartbeats 40000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root52 : Binary73.F4T1.weightAt 2 q52.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q52 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem root53 : Binary73.F4T1.weightAt 2 q53.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q53 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem root55 : Binary73.F4T1.weightAt 2 q55.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q55 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem root56 : Binary73.F4T1.weightAt 2 q56.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q56 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem pass12 (q : Binary73.F2E2.Key) (hq : q ∈ block12) : Binary73.E5T3.Pass q := by
  simp only [block12,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact ⟨3,(root52).1,Or.inr (root52).2⟩
  · exact ⟨3,(root53).1,Or.inr (root53).2⟩
  · exact ⟨3,(root55).1,Or.inr (root55).2⟩
  · exact ⟨3,(root56).1,Or.inr (root56).2⟩

#check Binary73.E5T3.root52
#check Binary73.E5T3.root53
#check Binary73.E5T3.root55
#check Binary73.E5T3.root56
#check Binary73.E5T3.pass12

#print axioms Binary73.E5T3.root52
#print axioms Binary73.E5T3.root53
#print axioms Binary73.E5T3.root55
#print axioms Binary73.E5T3.root56
#print axioms Binary73.E5T3.pass12

end Binary73.E5T3
