import Binary73.E5Test118
import Binary73.F2Check101
import Binary73.F4Frame89
import Binary73.E5KeysB118

namespace Binary73.E5T3
set_option maxHeartbeats 40000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root10 : Binary73.F4T1.weightAt 2 q10.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q10 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem root11 : Binary73.F4T1.weightAt 2 q11.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q11 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem root13 : Binary73.F4T1.weightAt 2 q13.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q13 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem root14 : Binary73.F4T1.weightAt 2 q14.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q14 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem pass9 (q : Binary73.F2E2.Key) (hq : q ∈ block9) : Binary73.E5T3.Pass q := by
  simp only [block9,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact ⟨3,(root10).1,Or.inr (root10).2⟩
  · exact ⟨3,(root11).1,Or.inr (root11).2⟩
  · exact ⟨3,(root13).1,Or.inr (root13).2⟩
  · exact ⟨3,(root14).1,Or.inr (root14).2⟩

#check Binary73.E5T3.root10
#check Binary73.E5T3.root11
#check Binary73.E5T3.root13
#check Binary73.E5T3.root14
#check Binary73.E5T3.pass9

#print axioms Binary73.E5T3.root10
#print axioms Binary73.E5T3.root11
#print axioms Binary73.E5T3.root13
#print axioms Binary73.E5T3.root14
#print axioms Binary73.E5T3.pass9

end Binary73.E5T3
