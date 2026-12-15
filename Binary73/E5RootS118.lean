import Binary73.E5Test118
import Binary73.F2Check101
import Binary73.F4Frame89
import Binary73.E5KeysD118

namespace Binary73.E5T3
set_option maxHeartbeats 40000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root108 : Binary73.F4T1.weightAt 2 q108.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q108 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem root109 : Binary73.F4T1.weightAt 2 q109.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q109 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem root111 : Binary73.F4T1.weightAt 2 q111.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q111 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem root112 : Binary73.F4T1.weightAt 2 q112.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Split q112 3 := by
  unfold Binary73.E5T3.Split
  constructor <;> decide +kernel

theorem pass18 (q : Binary73.F2E2.Key) (hq : q ∈ block18) : Binary73.E5T3.Pass q := by
  simp only [block18,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact ⟨3,(root108).1,Or.inr (root108).2⟩
  · exact ⟨3,(root109).1,Or.inr (root109).2⟩
  · exact ⟨3,(root111).1,Or.inr (root111).2⟩
  · exact ⟨3,(root112).1,Or.inr (root112).2⟩

#check Binary73.E5T3.root108
#check Binary73.E5T3.root109
#check Binary73.E5T3.root111
#check Binary73.E5T3.root112
#check Binary73.E5T3.pass18

#print axioms Binary73.E5T3.root108
#print axioms Binary73.E5T3.root109
#print axioms Binary73.E5T3.root111
#print axioms Binary73.E5T3.root112
#print axioms Binary73.E5T3.pass18

end Binary73.E5T3
