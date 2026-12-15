import Binary73.E5Test118
import Binary73.F2Check101
import Binary73.F4Frame89
import Binary73.E5KeysA118

namespace Binary73.E5T3
set_option maxHeartbeats 40000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root46 : Binary73.F4T1.weightAt 2 q46.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q46 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root47 : Binary73.F4T1.weightAt 2 q47.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q47 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root48 : Binary73.F4T1.weightAt 2 q48.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q48 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root49 : Binary73.F4T1.weightAt 2 q49.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q49 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root50 : Binary73.F4T1.weightAt 2 q50.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q50 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root51 : Binary73.F4T1.weightAt 2 q51.2.1.2.2 1 = 58 ∧
    Binary73.E5T3.Direct q51 1 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root54 : Binary73.F4T1.weightAt 2 q54.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Direct q54 3 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root57 : Binary73.F4T1.weightAt 2 q57.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Direct q57 3 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root60 : Binary73.F4T1.weightAt 2 q60.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Direct q60 3 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem root63 : Binary73.F4T1.weightAt 2 q63.2.1.2.2 3 = 58 ∧
    Binary73.E5T3.Direct q63 3 := by
  unfold Binary73.E5T3.Direct
  constructor <;> decide +kernel

theorem pass3 (q : Binary73.F2E2.Key) (hq : q ∈ block3) : Binary73.E5T3.Pass q := by
  simp only [block3,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨1,(root46).1,Or.inl (root46).2⟩
  · exact ⟨1,(root47).1,Or.inl (root47).2⟩
  · exact ⟨1,(root48).1,Or.inl (root48).2⟩
  · exact ⟨1,(root49).1,Or.inl (root49).2⟩
  · exact ⟨1,(root50).1,Or.inl (root50).2⟩
  · exact ⟨1,(root51).1,Or.inl (root51).2⟩
  · exact ⟨3,(root54).1,Or.inl (root54).2⟩
  · exact ⟨3,(root57).1,Or.inl (root57).2⟩
  · exact ⟨3,(root60).1,Or.inl (root60).2⟩
  · exact ⟨3,(root63).1,Or.inl (root63).2⟩

#check Binary73.E5T3.root46
#check Binary73.E5T3.root47
#check Binary73.E5T3.root48
#check Binary73.E5T3.root49
#check Binary73.E5T3.root50
#check Binary73.E5T3.root51
#check Binary73.E5T3.root54
#check Binary73.E5T3.root57
#check Binary73.E5T3.root60
#check Binary73.E5T3.root63
#check Binary73.E5T3.pass3

#print axioms Binary73.E5T3.root46
#print axioms Binary73.E5T3.root47
#print axioms Binary73.E5T3.root48
#print axioms Binary73.E5T3.root49
#print axioms Binary73.E5T3.root50
#print axioms Binary73.E5T3.root51
#print axioms Binary73.E5T3.root54
#print axioms Binary73.E5T3.root57
#print axioms Binary73.E5T3.root60
#print axioms Binary73.E5T3.root63
#print axioms Binary73.E5T3.pass3

end Binary73.E5T3
