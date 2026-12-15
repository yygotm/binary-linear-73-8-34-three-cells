import Binary73.E5Test118
import Binary73.F2Check101
import Binary73.F4Frame89
import Binary73.E5KeysC118

namespace Binary73.E5T3
set_option maxHeartbeats 40000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root22 : Binary73.F4T1.weightAt 2 q22.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q22 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem root23 : Binary73.F4T1.weightAt 2 q23.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q23 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem root25 : Binary73.F4T1.weightAt 2 q25.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q25 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem root26 : Binary73.F4T1.weightAt 2 q26.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q26 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem pass11 (q : Binary73.F2E2.Key) (hq : q ∈ block11) : Binary73.E5T3.Pass q := by
  simp only [block11,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact ⟨3,(root22).1,Or.inr (root22).2⟩
  · exact ⟨3,(root23).1,Or.inr (root23).2⟩
  · exact ⟨3,(root25).1,Or.inr (root25).2⟩
  · exact ⟨3,(root26).1,Or.inr (root26).2⟩

#check Binary73.E5T3.root22
#check Binary73.E5T3.root23
#check Binary73.E5T3.root25
#check Binary73.E5T3.root26
#check Binary73.E5T3.pass11

#print axioms Binary73.E5T3.root22
#print axioms Binary73.E5T3.root23
#print axioms Binary73.E5T3.root25
#print axioms Binary73.E5T3.root26
#print axioms Binary73.E5T3.pass11

end Binary73.E5T3
