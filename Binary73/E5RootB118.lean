import Binary73.E5Test118
import Binary73.F2Check101
import Binary73.F4Frame89
import Binary73.E5KeysA118

namespace Binary73.E5T3
set_option maxHeartbeats 40000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root24 : Binary73.F4T1.weightAt 2 q24.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Direct q24 3 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root27 : Binary73.F4T1.weightAt 2 q27.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Direct q27 3 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root28 : Binary73.F4T1.weightAt 2 q28.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q28 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root29 : Binary73.F4T1.weightAt 2 q29.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q29 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root30 : Binary73.F4T1.weightAt 2 q30.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q30 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root31 : Binary73.F4T1.weightAt 2 q31.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q31 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root32 : Binary73.F4T1.weightAt 2 q32.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q32 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root33 : Binary73.F4T1.weightAt 2 q33.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q33 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root34 : Binary73.F4T1.weightAt 2 q34.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q34 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root35 : Binary73.F4T1.weightAt 2 q35.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q35 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem pass1 (q : Binary73.F2E2.Key) (hq : q ∈ block1) : Binary73.E5T3.Pass q := by
  simp only [block1,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨3,(root24).1,Or.inl (root24).2⟩
  · exact ⟨3,(root27).1,Or.inl (root27).2⟩
  · exact ⟨1,(root28).1,Or.inl (root28).2⟩
  · exact ⟨1,(root29).1,Or.inl (root29).2⟩
  · exact ⟨1,(root30).1,Or.inl (root30).2⟩
  · exact ⟨1,(root31).1,Or.inl (root31).2⟩
  · exact ⟨1,(root32).1,Or.inl (root32).2⟩
  · exact ⟨1,(root33).1,Or.inl (root33).2⟩
  · exact ⟨1,(root34).1,Or.inl (root34).2⟩
  · exact ⟨1,(root35).1,Or.inl (root35).2⟩

#check Binary73.E5T3.root24
#check Binary73.E5T3.root27
#check Binary73.E5T3.root28
#check Binary73.E5T3.root29
#check Binary73.E5T3.root30
#check Binary73.E5T3.root31
#check Binary73.E5T3.root32
#check Binary73.E5T3.root33
#check Binary73.E5T3.root34
#check Binary73.E5T3.root35
#check Binary73.E5T3.pass1

#print axioms Binary73.E5T3.root24
#print axioms Binary73.E5T3.root27
#print axioms Binary73.E5T3.root28
#print axioms Binary73.E5T3.root29
#print axioms Binary73.E5T3.root30
#print axioms Binary73.E5T3.root31
#print axioms Binary73.E5T3.root32
#print axioms Binary73.E5T3.root33
#print axioms Binary73.E5T3.root34
#print axioms Binary73.E5T3.root35
#print axioms Binary73.E5T3.pass1

end Binary73.E5T3
