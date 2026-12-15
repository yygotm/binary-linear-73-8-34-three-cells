import Binary73.E5Test118
import Binary73.F2Check101
import Binary73.F4Frame89
import Binary73.E5KeysB118

namespace Binary73.E5T3
set_option maxHeartbeats 40000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root116 : Binary73.F4T1.weightAt 2 q116.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Direct q116 3 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root119 : Binary73.F4T1.weightAt 2 q119.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Direct q119 3 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root120 : Binary73.F4T1.weightAt 2 q120.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q120 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root121 : Binary73.F4T1.weightAt 2 q121.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q121 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root122 : Binary73.F4T1.weightAt 2 q122.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q122 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root123 : Binary73.F4T1.weightAt 2 q123.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q123 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root124 : Binary73.F4T1.weightAt 2 q124.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q124 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root125 : Binary73.F4T1.weightAt 2 q125.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q125 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root126 : Binary73.F4T1.weightAt 2 q126.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q126 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root127 : Binary73.F4T1.weightAt 2 q127.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q127 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem pass7 (q : Binary73.F2E2.Key) (hq : q ∈ block7) : Binary73.E5T3.Pass q := by
  simp only [block7,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨3,(root116).1,Or.inl (root116).2⟩
  · exact ⟨3,(root119).1,Or.inl (root119).2⟩
  · exact ⟨1,(root120).1,Or.inl (root120).2⟩
  · exact ⟨1,(root121).1,Or.inl (root121).2⟩
  · exact ⟨1,(root122).1,Or.inl (root122).2⟩
  · exact ⟨1,(root123).1,Or.inl (root123).2⟩
  · exact ⟨1,(root124).1,Or.inl (root124).2⟩
  · exact ⟨1,(root125).1,Or.inl (root125).2⟩
  · exact ⟨1,(root126).1,Or.inl (root126).2⟩
  · exact ⟨1,(root127).1,Or.inl (root127).2⟩

#check Binary73.E5T3.root116
#check Binary73.E5T3.root119
#check Binary73.E5T3.root120
#check Binary73.E5T3.root121
#check Binary73.E5T3.root122
#check Binary73.E5T3.root123
#check Binary73.E5T3.root124
#check Binary73.E5T3.root125
#check Binary73.E5T3.root126
#check Binary73.E5T3.root127
#check Binary73.E5T3.pass7

#print axioms Binary73.E5T3.root116
#print axioms Binary73.E5T3.root119
#print axioms Binary73.E5T3.root120
#print axioms Binary73.E5T3.root121
#print axioms Binary73.E5T3.root122
#print axioms Binary73.E5T3.root123
#print axioms Binary73.E5T3.root124
#print axioms Binary73.E5T3.root125
#print axioms Binary73.E5T3.root126
#print axioms Binary73.E5T3.root127
#print axioms Binary73.E5T3.pass7

end Binary73.E5T3
