import Binary73.E5Test118
import Binary73.F2Check101
import Binary73.F4Frame89
import Binary73.E5KeysA118

namespace Binary73.E5T3
set_option maxHeartbeats 40000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root0 : Binary73.F4T1.weightAt 2 q0.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q0 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root1 : Binary73.F4T1.weightAt 2 q1.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q1 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root2 : Binary73.F4T1.weightAt 2 q2.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q2 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root3 : Binary73.F4T1.weightAt 2 q3.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q3 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root6 : Binary73.F4T1.weightAt 2 q6.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Direct q6 3 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root9 : Binary73.F4T1.weightAt 2 q9.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Direct q9 3 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root12 : Binary73.F4T1.weightAt 2 q12.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Direct q12 3 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root15 : Binary73.F4T1.weightAt 2 q15.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Direct q15 3 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root18 : Binary73.F4T1.weightAt 2 q18.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Direct q18 3 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root21 : Binary73.F4T1.weightAt 2 q21.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Direct q21 3 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem pass0 (q : Binary73.F2E2.Key) (hq : q ∈ block0) : Binary73.E5T3.Pass q := by
  simp only [block0,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨1,(root0).1,Or.inl (root0).2⟩
  · exact ⟨1,(root1).1,Or.inl (root1).2⟩
  · exact ⟨1,(root2).1,Or.inl (root2).2⟩
  · exact ⟨1,(root3).1,Or.inl (root3).2⟩
  · exact ⟨3,(root6).1,Or.inl (root6).2⟩
  · exact ⟨3,(root9).1,Or.inl (root9).2⟩
  · exact ⟨3,(root12).1,Or.inl (root12).2⟩
  · exact ⟨3,(root15).1,Or.inl (root15).2⟩
  · exact ⟨3,(root18).1,Or.inl (root18).2⟩
  · exact ⟨3,(root21).1,Or.inl (root21).2⟩

#check Binary73.E5T3.root0
#check Binary73.E5T3.root1
#check Binary73.E5T3.root2
#check Binary73.E5T3.root3
#check Binary73.E5T3.root6
#check Binary73.E5T3.root9
#check Binary73.E5T3.root12
#check Binary73.E5T3.root15
#check Binary73.E5T3.root18
#check Binary73.E5T3.root21
#check Binary73.E5T3.pass0

#print axioms Binary73.E5T3.root0
#print axioms Binary73.E5T3.root1
#print axioms Binary73.E5T3.root2
#print axioms Binary73.E5T3.root3
#print axioms Binary73.E5T3.root6
#print axioms Binary73.E5T3.root9
#print axioms Binary73.E5T3.root12
#print axioms Binary73.E5T3.root15
#print axioms Binary73.E5T3.root18
#print axioms Binary73.E5T3.root21
#print axioms Binary73.E5T3.pass0

end Binary73.E5T3
