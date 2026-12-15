import Binary73.E5Test118
import Binary73.F2Check101
import Binary73.F4Frame89
import Binary73.E5KeysD118

namespace Binary73.E5T3
set_option maxHeartbeats 40000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root70 : Binary73.F4T1.weightAt 2 q70.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q70 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem root71 : Binary73.F4T1.weightAt 2 q71.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q71 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem root73 : Binary73.F4T1.weightAt 2 q73.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q73 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem root74 : Binary73.F4T1.weightAt 2 q74.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q74 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem pass15 (q : Binary73.F2E2.Key) (hq : q ∈ block15) : Binary73.E5T3.Pass q := by
  simp only [block15,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact ⟨3,(root70).1,Or.inr (root70).2⟩
  · exact ⟨3,(root71).1,Or.inr (root71).2⟩
  · exact ⟨3,(root73).1,Or.inr (root73).2⟩
  · exact ⟨3,(root74).1,Or.inr (root74).2⟩

#check Binary73.E5T3.root70
#check Binary73.E5T3.root71
#check Binary73.E5T3.root73
#check Binary73.E5T3.root74
#check Binary73.E5T3.pass15

#print axioms Binary73.E5T3.root70
#print axioms Binary73.E5T3.root71
#print axioms Binary73.E5T3.root73
#print axioms Binary73.E5T3.root74
#print axioms Binary73.E5T3.pass15

end Binary73.E5T3
