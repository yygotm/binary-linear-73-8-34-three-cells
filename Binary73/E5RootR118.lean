import Binary73.E5Test118
import Binary73.F2Check101
import Binary73.F4Frame89
import Binary73.E5KeysD118

namespace Binary73.E5T3
set_option maxHeartbeats 40000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root102 : Binary73.F4T1.weightAt 2 q102.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q102 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem root103 : Binary73.F4T1.weightAt 2 q103.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q103 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem root105 : Binary73.F4T1.weightAt 2 q105.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q105 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem root106 : Binary73.F4T1.weightAt 2 q106.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q106 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem pass17 (q : Binary73.F2E2.Key) (hq : q ∈ block17) : Binary73.E5T3.Pass q := by
  simp only [block17,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact ⟨3,(root102).1,Or.inr (root102).2⟩
  · exact ⟨3,(root103).1,Or.inr (root103).2⟩
  · exact ⟨3,(root105).1,Or.inr (root105).2⟩
  · exact ⟨3,(root106).1,Or.inr (root106).2⟩

#check Binary73.E5T3.root102
#check Binary73.E5T3.root103
#check Binary73.E5T3.root105
#check Binary73.E5T3.root106
#check Binary73.E5T3.pass17

#print axioms Binary73.E5T3.root102
#print axioms Binary73.E5T3.root103
#print axioms Binary73.E5T3.root105
#print axioms Binary73.E5T3.root106
#print axioms Binary73.E5T3.pass17

end Binary73.E5T3
