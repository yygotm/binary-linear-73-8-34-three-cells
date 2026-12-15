import Binary73.E5Test118
import Binary73.F2Check101
import Binary73.F4Frame89
import Binary73.E5KeysB118

namespace Binary73.E5T3
set_option maxHeartbeats 40000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root92 : Binary73.F4T1.weightAt 2 q92.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q92 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root93 : Binary73.F4T1.weightAt 2 q93.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q93 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root94 : Binary73.F4T1.weightAt 2 q94.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q94 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root95 : Binary73.F4T1.weightAt 2 q95.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q95 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root98 : Binary73.F4T1.weightAt 2 q98.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Direct q98 3 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root101 : Binary73.F4T1.weightAt 2 q101.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Direct q101 3 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root104 : Binary73.F4T1.weightAt 2 q104.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Direct q104 3 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root107 : Binary73.F4T1.weightAt 2 q107.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Direct q107 3 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root110 : Binary73.F4T1.weightAt 2 q110.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Direct q110 3 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root113 : Binary73.F4T1.weightAt 2 q113.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Direct q113 3 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem pass6 (q : Binary73.F2E2.Key) (hq : q ∈ block6) : Binary73.E5T3.Pass q := by
  simp only [block6,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨1,(root92).1,Or.inl (root92).2⟩
  · exact ⟨1,(root93).1,Or.inl (root93).2⟩
  · exact ⟨1,(root94).1,Or.inl (root94).2⟩
  · exact ⟨1,(root95).1,Or.inl (root95).2⟩
  · exact ⟨3,(root98).1,Or.inl (root98).2⟩
  · exact ⟨3,(root101).1,Or.inl (root101).2⟩
  · exact ⟨3,(root104).1,Or.inl (root104).2⟩
  · exact ⟨3,(root107).1,Or.inl (root107).2⟩
  · exact ⟨3,(root110).1,Or.inl (root110).2⟩
  · exact ⟨3,(root113).1,Or.inl (root113).2⟩

#check Binary73.E5T3.root92
#check Binary73.E5T3.root93
#check Binary73.E5T3.root94
#check Binary73.E5T3.root95
#check Binary73.E5T3.root98
#check Binary73.E5T3.root101
#check Binary73.E5T3.root104
#check Binary73.E5T3.root107
#check Binary73.E5T3.root110
#check Binary73.E5T3.root113
#check Binary73.E5T3.pass6

#print axioms Binary73.E5T3.root92
#print axioms Binary73.E5T3.root93
#print axioms Binary73.E5T3.root94
#print axioms Binary73.E5T3.root95
#print axioms Binary73.E5T3.root98
#print axioms Binary73.E5T3.root101
#print axioms Binary73.E5T3.root104
#print axioms Binary73.E5T3.root107
#print axioms Binary73.E5T3.root110
#print axioms Binary73.E5T3.root113
#print axioms Binary73.E5T3.pass6

end Binary73.E5T3
