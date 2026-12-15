import Binary73.E7One120
import Binary73.F2Check101
import Binary73.E7KeysA120

namespace Binary73.E7T1
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root36 : Binary73.E7T1.One q36 5 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root37 : Binary73.E7T1.One q37 5 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root38 : Binary73.E7T1.One q38 5 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root39 : Binary73.E7T1.One q39 5 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root40 : Binary73.E7T1.One q40 1 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root41 : Binary73.E7T1.One q41 1 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root42 : Binary73.E7T1.One q42 1 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root43 : Binary73.E7T1.One q43 1 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root44 : Binary73.E7T1.One q44 1 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root45 : Binary73.E7T1.One q45 1 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root46 : Binary73.E7T1.One q46 1 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root47 : Binary73.E7T1.One q47 1 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem pass3 (q : Binary73.F2E2.Key) (hq : q ∈ block3) : ∃ i, Binary73.E7T1.One q i := by
  simp only [block3,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨5,root36⟩
  · exact ⟨5,root37⟩
  · exact ⟨5,root38⟩
  · exact ⟨5,root39⟩
  · exact ⟨1,root40⟩
  · exact ⟨1,root41⟩
  · exact ⟨1,root42⟩
  · exact ⟨1,root43⟩
  · exact ⟨1,root44⟩
  · exact ⟨1,root45⟩
  · exact ⟨1,root46⟩
  · exact ⟨1,root47⟩

#check Binary73.E7T1.root36
#check Binary73.E7T1.root37
#check Binary73.E7T1.root38
#check Binary73.E7T1.root39
#check Binary73.E7T1.root40
#check Binary73.E7T1.root41
#check Binary73.E7T1.root42
#check Binary73.E7T1.root43
#check Binary73.E7T1.root44
#check Binary73.E7T1.root45
#check Binary73.E7T1.root46
#check Binary73.E7T1.root47
#check Binary73.E7T1.pass3

#print axioms Binary73.E7T1.root36
#print axioms Binary73.E7T1.root37
#print axioms Binary73.E7T1.root38
#print axioms Binary73.E7T1.root39
#print axioms Binary73.E7T1.root40
#print axioms Binary73.E7T1.root41
#print axioms Binary73.E7T1.root42
#print axioms Binary73.E7T1.root43
#print axioms Binary73.E7T1.root44
#print axioms Binary73.E7T1.root45
#print axioms Binary73.E7T1.root46
#print axioms Binary73.E7T1.root47
#print axioms Binary73.E7T1.pass3

end Binary73.E7T1
