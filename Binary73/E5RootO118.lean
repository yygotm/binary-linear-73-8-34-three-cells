import Binary73.E5Test118
import Binary73.F2Check101
import Binary73.F4Frame89
import Binary73.E5KeysC118

namespace Binary73.E5T3
set_option maxHeartbeats 40000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root64 : Binary73.F4T1.weightAt 2 q64.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q64 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem root65 : Binary73.F4T1.weightAt 2 q65.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q65 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem root67 : Binary73.F4T1.weightAt 2 q67.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q67 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem root68 : Binary73.F4T1.weightAt 2 q68.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q68 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem pass14 (q : Binary73.F2E2.Key) (hq : q ∈ block14) : Binary73.E5T3.Pass q := by
  simp only [block14,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact ⟨3,(root64).1,Or.inr (root64).2⟩
  · exact ⟨3,(root65).1,Or.inr (root65).2⟩
  · exact ⟨3,(root67).1,Or.inr (root67).2⟩
  · exact ⟨3,(root68).1,Or.inr (root68).2⟩

#check Binary73.E5T3.root64
#check Binary73.E5T3.root65
#check Binary73.E5T3.root67
#check Binary73.E5T3.root68
#check Binary73.E5T3.pass14

#print axioms Binary73.E5T3.root64
#print axioms Binary73.E5T3.root65
#print axioms Binary73.E5T3.root67
#print axioms Binary73.E5T3.root68
#print axioms Binary73.E5T3.pass14

end Binary73.E5T3
