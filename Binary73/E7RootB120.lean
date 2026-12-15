import Binary73.E7One120
import Binary73.F2Check101
import Binary73.E7KeysA120

namespace Binary73.E7T1
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root12 : Binary73.E7T1.One q12 7 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root13 : Binary73.E7T1.One q13 7 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root14 : Binary73.E7T1.One q14 7 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root15 : Binary73.E7T1.One q15 7 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root16 : Binary73.E7T1.One q16 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root17 : Binary73.E7T1.One q17 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root18 : Binary73.E7T1.One q18 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root19 : Binary73.E7T1.One q19 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root20 : Binary73.E7T1.One q20 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root21 : Binary73.E7T1.One q21 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root22 : Binary73.E7T1.One q22 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root23 : Binary73.E7T1.One q23 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem pass1 (q : Binary73.F2E2.Key) (hq : q ∈ block1) : ∃ i, Binary73.E7T1.One q i := by
  simp only [block1,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨7,root12⟩
  · exact ⟨7,root13⟩
  · exact ⟨7,root14⟩
  · exact ⟨7,root15⟩
  · exact ⟨3,root16⟩
  · exact ⟨3,root17⟩
  · exact ⟨3,root18⟩
  · exact ⟨3,root19⟩
  · exact ⟨3,root20⟩
  · exact ⟨3,root21⟩
  · exact ⟨3,root22⟩
  · exact ⟨3,root23⟩

#check Binary73.E7T1.root12
#check Binary73.E7T1.root13
#check Binary73.E7T1.root14
#check Binary73.E7T1.root15
#check Binary73.E7T1.root16
#check Binary73.E7T1.root17
#check Binary73.E7T1.root18
#check Binary73.E7T1.root19
#check Binary73.E7T1.root20
#check Binary73.E7T1.root21
#check Binary73.E7T1.root22
#check Binary73.E7T1.root23
#check Binary73.E7T1.pass1

#print axioms Binary73.E7T1.root12
#print axioms Binary73.E7T1.root13
#print axioms Binary73.E7T1.root14
#print axioms Binary73.E7T1.root15
#print axioms Binary73.E7T1.root16
#print axioms Binary73.E7T1.root17
#print axioms Binary73.E7T1.root18
#print axioms Binary73.E7T1.root19
#print axioms Binary73.E7T1.root20
#print axioms Binary73.E7T1.root21
#print axioms Binary73.E7T1.root22
#print axioms Binary73.E7T1.root23
#print axioms Binary73.E7T1.pass1

end Binary73.E7T1
