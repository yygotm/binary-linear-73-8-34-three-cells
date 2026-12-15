import Binary73.E5Test118
import Binary73.F2Check101
import Binary73.F4Frame89
import Binary73.E5KeysD118

namespace Binary73.E5T3
set_option maxHeartbeats 40000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root96 : Binary73.F4T1.weightAt 2 q96.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q96 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem root97 : Binary73.F4T1.weightAt 2 q97.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q97 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem root99 : Binary73.F4T1.weightAt 2 q99.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q99 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem root100 : Binary73.F4T1.weightAt 2 q100.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q100 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem pass16 (q : Binary73.F2E2.Key) (hq : q ∈ block16) : Binary73.E5T3.Pass q := by
  simp only [block16,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact ⟨3,(root96).1,Or.inr (root96).2⟩
  · exact ⟨3,(root97).1,Or.inr (root97).2⟩
  · exact ⟨3,(root99).1,Or.inr (root99).2⟩
  · exact ⟨3,(root100).1,Or.inr (root100).2⟩

#check Binary73.E5T3.root96
#check Binary73.E5T3.root97
#check Binary73.E5T3.root99
#check Binary73.E5T3.root100
#check Binary73.E5T3.pass16

#print axioms Binary73.E5T3.root96
#print axioms Binary73.E5T3.root97
#print axioms Binary73.E5T3.root99
#print axioms Binary73.E5T3.root100
#print axioms Binary73.E5T3.pass16

end Binary73.E5T3
