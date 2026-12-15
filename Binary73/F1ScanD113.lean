import Binary73.F1Check113
import Binary73.F1Tables113

namespace Binary73.F1E7
set_option maxHeartbeats 26000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

/-- fList 0, positions 186 through 186 (zero based). -/
theorem band48_0 : bandOK dense48 bs0 = true := by decide +kernel
theorem band48_1 : bandOK dense48 bs1 = true := by decide +kernel
theorem band48_2 : bandOK dense48 bs2 = true := by decide +kernel
theorem band48_3 : bandOK dense48 bs3 = true := by decide +kernel
theorem band48_4 : bandOK dense48 bs4 = true := by decide +kernel
theorem band48_5 : bandOK dense48 bs5 = true := by decide +kernel
theorem band48_6 : bandOK dense48 bs6 = true := by decide +kernel
theorem band48_7 : bandOK dense48 bs7 = true := by decide +kernel

theorem group48 : fs48.all (screen 0) = true := by
  have good : screen 0 dense48 = true := by
    apply join_bands
    intro bs mem
    simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact band48_0
    · exact band48_1
    · exact band48_2
    · exact band48_3
    · exact band48_4
    · exact band48_5
    · exact band48_6
    · exact band48_7
  change (screen 0 dense48 && true) = true
  rw [good] <;> rfl

#check Binary73.F1E7.band48_0
#check Binary73.F1E7.band48_1
#check Binary73.F1E7.band48_2
#check Binary73.F1E7.band48_3
#check Binary73.F1E7.band48_4
#check Binary73.F1E7.band48_5
#check Binary73.F1E7.band48_6
#check Binary73.F1E7.band48_7
#check Binary73.F1E7.group48

#print axioms Binary73.F1E7.band48_0
#print axioms Binary73.F1E7.band48_1
#print axioms Binary73.F1E7.band48_2
#print axioms Binary73.F1E7.band48_3
#print axioms Binary73.F1E7.band48_4
#print axioms Binary73.F1E7.band48_5
#print axioms Binary73.F1E7.band48_6
#print axioms Binary73.F1E7.band48_7
#print axioms Binary73.F1E7.group48

end Binary73.F1E7
