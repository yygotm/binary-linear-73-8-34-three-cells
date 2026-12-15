import Binary73.F1Check113
import Binary73.F1Tables113

namespace Binary73.F1E7
set_option maxHeartbeats 26000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

/-- fList 0, positions 49 through 49 (zero based). -/
theorem band13_0 : bandOK dense13 bs0 = true := by decide +kernel
theorem band13_1 : bandOK dense13 bs1 = true := by decide +kernel
theorem band13_2 : bandOK dense13 bs2 = true := by decide +kernel
theorem band13_3 : bandOK dense13 bs3 = true := by decide +kernel
theorem band13_4 : bandOK dense13 bs4 = true := by decide +kernel
theorem band13_5 : bandOK dense13 bs5 = true := by decide +kernel
theorem band13_6 : bandOK dense13 bs6 = true := by decide +kernel
theorem band13_7 : bandOK dense13 bs7 = true := by decide +kernel

theorem group13 : fs13.all (screen 0) = true := by
  have good : screen 0 dense13 = true := by
    apply join_bands
    intro bs mem
    simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact band13_0
    · exact band13_1
    · exact band13_2
    · exact band13_3
    · exact band13_4
    · exact band13_5
    · exact band13_6
    · exact band13_7
  change (screen 0 dense13 && true) = true
  rw [good] <;> rfl

#check Binary73.F1E7.band13_0
#check Binary73.F1E7.band13_1
#check Binary73.F1E7.band13_2
#check Binary73.F1E7.band13_3
#check Binary73.F1E7.band13_4
#check Binary73.F1E7.band13_5
#check Binary73.F1E7.band13_6
#check Binary73.F1E7.band13_7
#check Binary73.F1E7.group13

#print axioms Binary73.F1E7.band13_0
#print axioms Binary73.F1E7.band13_1
#print axioms Binary73.F1E7.band13_2
#print axioms Binary73.F1E7.band13_3
#print axioms Binary73.F1E7.band13_4
#print axioms Binary73.F1E7.band13_5
#print axioms Binary73.F1E7.band13_6
#print axioms Binary73.F1E7.band13_7
#print axioms Binary73.F1E7.group13

end Binary73.F1E7
