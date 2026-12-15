import Binary73.F1Check113
import Binary73.F1Tables113

namespace Binary73.F1E7
set_option maxHeartbeats 26000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

/-- fList 0, positions 219 through 219 (zero based). -/
theorem band57_0 : bandOK dense57 bs0 = true := by decide +kernel
theorem band57_1 : bandOK dense57 bs1 = true := by decide +kernel
theorem band57_2 : bandOK dense57 bs2 = true := by decide +kernel
theorem band57_3 : bandOK dense57 bs3 = true := by decide +kernel
theorem band57_4 : bandOK dense57 bs4 = true := by decide +kernel
theorem band57_5 : bandOK dense57 bs5 = true := by decide +kernel
theorem band57_6 : bandOK dense57 bs6 = true := by decide +kernel
theorem band57_7 : bandOK dense57 bs7 = true := by decide +kernel

theorem group57 : fs57.all (screen 0) = true := by
  have good : screen 0 dense57 = true := by
    apply join_bands
    intro bs mem
    simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact band57_0
    · exact band57_1
    · exact band57_2
    · exact band57_3
    · exact band57_4
    · exact band57_5
    · exact band57_6
    · exact band57_7
  change (screen 0 dense57 && true) = true
  rw [good] <;> rfl

#check Binary73.F1E7.band57_0
#check Binary73.F1E7.band57_1
#check Binary73.F1E7.band57_2
#check Binary73.F1E7.band57_3
#check Binary73.F1E7.band57_4
#check Binary73.F1E7.band57_5
#check Binary73.F1E7.band57_6
#check Binary73.F1E7.band57_7
#check Binary73.F1E7.group57

#print axioms Binary73.F1E7.band57_0
#print axioms Binary73.F1E7.band57_1
#print axioms Binary73.F1E7.band57_2
#print axioms Binary73.F1E7.band57_3
#print axioms Binary73.F1E7.band57_4
#print axioms Binary73.F1E7.band57_5
#print axioms Binary73.F1E7.band57_6
#print axioms Binary73.F1E7.band57_7
#print axioms Binary73.F1E7.group57

end Binary73.F1E7
