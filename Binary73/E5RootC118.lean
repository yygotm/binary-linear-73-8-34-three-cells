import Binary73.E5Test118
import Binary73.F2Check101
import Binary73.F4Frame89
import Binary73.E5KeysA118

namespace Binary73.E5T3
set_option maxHeartbeats 40000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root36 : Binary73.F4T1.weightAt 2 q36.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q36 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root37 : Binary73.F4T1.weightAt 2 q37.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q37 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root38 : Binary73.F4T1.weightAt 2 q38.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q38 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root39 : Binary73.F4T1.weightAt 2 q39.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q39 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root40 : Binary73.F4T1.weightAt 2 q40.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q40 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root41 : Binary73.F4T1.weightAt 2 q41.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q41 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root42 : Binary73.F4T1.weightAt 2 q42.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q42 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root43 : Binary73.F4T1.weightAt 2 q43.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q43 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root44 : Binary73.F4T1.weightAt 2 q44.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q44 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root45 : Binary73.F4T1.weightAt 2 q45.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q45 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem pass2 (q : Binary73.F2E2.Key) (hq : q ∈ block2) : Binary73.E5T3.Pass q := by
  simp only [block2,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨1,(root36).1,Or.inl (root36).2⟩
  · exact ⟨1,(root37).1,Or.inl (root37).2⟩
  · exact ⟨1,(root38).1,Or.inl (root38).2⟩
  · exact ⟨1,(root39).1,Or.inl (root39).2⟩
  · exact ⟨1,(root40).1,Or.inl (root40).2⟩
  · exact ⟨1,(root41).1,Or.inl (root41).2⟩
  · exact ⟨1,(root42).1,Or.inl (root42).2⟩
  · exact ⟨1,(root43).1,Or.inl (root43).2⟩
  · exact ⟨1,(root44).1,Or.inl (root44).2⟩
  · exact ⟨1,(root45).1,Or.inl (root45).2⟩

#check Binary73.E5T3.root36
#check Binary73.E5T3.root37
#check Binary73.E5T3.root38
#check Binary73.E5T3.root39
#check Binary73.E5T3.root40
#check Binary73.E5T3.root41
#check Binary73.E5T3.root42
#check Binary73.E5T3.root43
#check Binary73.E5T3.root44
#check Binary73.E5T3.root45
#check Binary73.E5T3.pass2

#print axioms Binary73.E5T3.root36
#print axioms Binary73.E5T3.root37
#print axioms Binary73.E5T3.root38
#print axioms Binary73.E5T3.root39
#print axioms Binary73.E5T3.root40
#print axioms Binary73.E5T3.root41
#print axioms Binary73.E5T3.root42
#print axioms Binary73.E5T3.root43
#print axioms Binary73.E5T3.root44
#print axioms Binary73.E5T3.root45
#print axioms Binary73.E5T3.pass2

end Binary73.E5T3
