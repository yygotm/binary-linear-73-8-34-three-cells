import Binary73.E5Test118
import Binary73.F2Check101
import Binary73.F4Frame89
import Binary73.E5KeysB118

namespace Binary73.E5T3
set_option maxHeartbeats 40000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root82 : Binary73.F4T1.weightAt 2 q82.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q82 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root83 : Binary73.F4T1.weightAt 2 q83.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q83 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root84 : Binary73.F4T1.weightAt 2 q84.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q84 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root85 : Binary73.F4T1.weightAt 2 q85.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q85 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root86 : Binary73.F4T1.weightAt 2 q86.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q86 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root87 : Binary73.F4T1.weightAt 2 q87.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q87 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root88 : Binary73.F4T1.weightAt 2 q88.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q88 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root89 : Binary73.F4T1.weightAt 2 q89.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q89 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root90 : Binary73.F4T1.weightAt 2 q90.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q90 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root91 : Binary73.F4T1.weightAt 2 q91.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q91 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem pass5 (q : Binary73.F2E2.Key) (hq : q ∈ block5) : Binary73.E5T3.Pass q := by
  simp only [block5,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨1,(root82).1,Or.inl (root82).2⟩
  · exact ⟨1,(root83).1,Or.inl (root83).2⟩
  · exact ⟨1,(root84).1,Or.inl (root84).2⟩
  · exact ⟨1,(root85).1,Or.inl (root85).2⟩
  · exact ⟨1,(root86).1,Or.inl (root86).2⟩
  · exact ⟨1,(root87).1,Or.inl (root87).2⟩
  · exact ⟨1,(root88).1,Or.inl (root88).2⟩
  · exact ⟨1,(root89).1,Or.inl (root89).2⟩
  · exact ⟨1,(root90).1,Or.inl (root90).2⟩
  · exact ⟨1,(root91).1,Or.inl (root91).2⟩

#check Binary73.E5T3.root82
#check Binary73.E5T3.root83
#check Binary73.E5T3.root84
#check Binary73.E5T3.root85
#check Binary73.E5T3.root86
#check Binary73.E5T3.root87
#check Binary73.E5T3.root88
#check Binary73.E5T3.root89
#check Binary73.E5T3.root90
#check Binary73.E5T3.root91
#check Binary73.E5T3.pass5

#print axioms Binary73.E5T3.root82
#print axioms Binary73.E5T3.root83
#print axioms Binary73.E5T3.root84
#print axioms Binary73.E5T3.root85
#print axioms Binary73.E5T3.root86
#print axioms Binary73.E5T3.root87
#print axioms Binary73.E5T3.root88
#print axioms Binary73.E5T3.root89
#print axioms Binary73.E5T3.root90
#print axioms Binary73.E5T3.root91
#print axioms Binary73.E5T3.pass5

end Binary73.E5T3
