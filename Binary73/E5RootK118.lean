import Binary73.E5Test118
import Binary73.F2Check101
import Binary73.F4Frame89
import Binary73.E5KeysC118

namespace Binary73.E5T3
set_option maxHeartbeats 40000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root16 : Binary73.F4T1.weightAt 2 q16.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q16 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem root17 : Binary73.F4T1.weightAt 2 q17.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q17 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem root19 : Binary73.F4T1.weightAt 2 q19.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q19 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem root20 : Binary73.F4T1.weightAt 2 q20.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q20 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem pass10 (q : Binary73.F2E2.Key) (hq : q ∈ block10) : Binary73.E5T3.Pass q := by
  simp only [block10,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact ⟨3,(root16).1,Or.inr (root16).2⟩
  · exact ⟨3,(root17).1,Or.inr (root17).2⟩
  · exact ⟨3,(root19).1,Or.inr (root19).2⟩
  · exact ⟨3,(root20).1,Or.inr (root20).2⟩

#check Binary73.E5T3.root16
#check Binary73.E5T3.root17
#check Binary73.E5T3.root19
#check Binary73.E5T3.root20
#check Binary73.E5T3.pass10

#print axioms Binary73.E5T3.root16
#print axioms Binary73.E5T3.root17
#print axioms Binary73.E5T3.root19
#print axioms Binary73.E5T3.root20
#print axioms Binary73.E5T3.pass10

end Binary73.E5T3
