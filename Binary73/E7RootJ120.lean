import Binary73.E7One120
import Binary73.F2Check101
import Binary73.E7KeysB120

namespace Binary73.E7T1
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root108 : Binary73.E7T1.One q108 11 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root109 : Binary73.E7T1.One q109 11 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root110 : Binary73.E7T1.One q110 11 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root111 : Binary73.E7T1.One q111 11 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root112 : Binary73.E7T1.One q112 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root113 : Binary73.E7T1.One q113 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root114 : Binary73.E7T1.One q114 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root115 : Binary73.E7T1.One q115 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root116 : Binary73.E7T1.One q116 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root117 : Binary73.E7T1.One q117 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root118 : Binary73.E7T1.One q118 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem root119 : Binary73.E7T1.One q119 3 := by
  unfold Binary73.E7T1.One
  decide +kernel

theorem pass9 (q : Binary73.F2E2.Key) (hq : q ∈ block9) : ∃ i, Binary73.E7T1.One q i := by
  simp only [block9,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨11,root108⟩
  · exact ⟨11,root109⟩
  · exact ⟨11,root110⟩
  · exact ⟨11,root111⟩
  · exact ⟨3,root112⟩
  · exact ⟨3,root113⟩
  · exact ⟨3,root114⟩
  · exact ⟨3,root115⟩
  · exact ⟨3,root116⟩
  · exact ⟨3,root117⟩
  · exact ⟨3,root118⟩
  · exact ⟨3,root119⟩

#check Binary73.E7T1.root108
#check Binary73.E7T1.root109
#check Binary73.E7T1.root110
#check Binary73.E7T1.root111
#check Binary73.E7T1.root112
#check Binary73.E7T1.root113
#check Binary73.E7T1.root114
#check Binary73.E7T1.root115
#check Binary73.E7T1.root116
#check Binary73.E7T1.root117
#check Binary73.E7T1.root118
#check Binary73.E7T1.root119
#check Binary73.E7T1.pass9

#print axioms Binary73.E7T1.root108
#print axioms Binary73.E7T1.root109
#print axioms Binary73.E7T1.root110
#print axioms Binary73.E7T1.root111
#print axioms Binary73.E7T1.root112
#print axioms Binary73.E7T1.root113
#print axioms Binary73.E7T1.root114
#print axioms Binary73.E7T1.root115
#print axioms Binary73.E7T1.root116
#print axioms Binary73.E7T1.root117
#print axioms Binary73.E7T1.root118
#print axioms Binary73.E7T1.root119
#print axioms Binary73.E7T1.pass9

end Binary73.E7T1
