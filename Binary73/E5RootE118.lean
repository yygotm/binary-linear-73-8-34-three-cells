import Binary73.E5Test118
import Binary73.F2Check101
import Binary73.F4Frame89
import Binary73.E5KeysA118

namespace Binary73.E5T3
set_option maxHeartbeats 40000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root66 : Binary73.F4T1.weightAt 2 q66.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Direct q66 3 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root69 : Binary73.F4T1.weightAt 2 q69.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Direct q69 3 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root72 : Binary73.F4T1.weightAt 2 q72.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Direct q72 3 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root75 : Binary73.F4T1.weightAt 2 q75.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Direct q75 3 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root76 : Binary73.F4T1.weightAt 2 q76.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q76 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root77 : Binary73.F4T1.weightAt 2 q77.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q77 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root78 : Binary73.F4T1.weightAt 2 q78.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q78 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root79 : Binary73.F4T1.weightAt 2 q79.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q79 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root80 : Binary73.F4T1.weightAt 2 q80.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q80 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root81 : Binary73.F4T1.weightAt 2 q81.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q81 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem pass4 (q : Binary73.F2E2.Key) (hq : q ∈ block4) : Binary73.E5T3.Pass q := by
  simp only [block4,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨3,(root66).1,Or.inl (root66).2⟩
  · exact ⟨3,(root69).1,Or.inl (root69).2⟩
  · exact ⟨3,(root72).1,Or.inl (root72).2⟩
  · exact ⟨3,(root75).1,Or.inl (root75).2⟩
  · exact ⟨1,(root76).1,Or.inl (root76).2⟩
  · exact ⟨1,(root77).1,Or.inl (root77).2⟩
  · exact ⟨1,(root78).1,Or.inl (root78).2⟩
  · exact ⟨1,(root79).1,Or.inl (root79).2⟩
  · exact ⟨1,(root80).1,Or.inl (root80).2⟩
  · exact ⟨1,(root81).1,Or.inl (root81).2⟩

#check Binary73.E5T3.root66
#check Binary73.E5T3.root69
#check Binary73.E5T3.root72
#check Binary73.E5T3.root75
#check Binary73.E5T3.root76
#check Binary73.E5T3.root77
#check Binary73.E5T3.root78
#check Binary73.E5T3.root79
#check Binary73.E5T3.root80
#check Binary73.E5T3.root81
#check Binary73.E5T3.pass4

#print axioms Binary73.E5T3.root66
#print axioms Binary73.E5T3.root69
#print axioms Binary73.E5T3.root72
#print axioms Binary73.E5T3.root75
#print axioms Binary73.E5T3.root76
#print axioms Binary73.E5T3.root77
#print axioms Binary73.E5T3.root78
#print axioms Binary73.E5T3.root79
#print axioms Binary73.E5T3.root80
#print axioms Binary73.E5T3.root81
#print axioms Binary73.E5T3.pass4

end Binary73.E5T3
