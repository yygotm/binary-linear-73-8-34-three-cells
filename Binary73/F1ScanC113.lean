import Binary73.F1Check113
import Binary73.F1Tables113

namespace Binary73.F1E7
set_option maxHeartbeats 26000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

/-- fList 0, positions 0 through 0 (zero based). -/
theorem band0_0 : bandOK dense0 bs0 = true := by decide +kernel
theorem band0_1 : bandOK dense0 bs1 = true := by decide +kernel
theorem band0_2 : bandOK dense0 bs2 = true := by decide +kernel
theorem band0_3 : bandOK dense0 bs3 = true := by decide +kernel
theorem band0_4 : bandOK dense0 bs4 = true := by decide +kernel
theorem band0_5 : bandOK dense0 bs5 = true := by decide +kernel
theorem band0_6 : bandOK dense0 bs6 = true := by decide +kernel
theorem band0_7 : bandOK dense0 bs7 = true := by decide +kernel

theorem group0 : fs0.all (screen 0) = true := by
  have good : screen 0 dense0 = true := by
    apply join_bands
    intro bs mem
    simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact band0_0
    · exact band0_1
    · exact band0_2
    · exact band0_3
    · exact band0_4
    · exact band0_5
    · exact band0_6
    · exact band0_7
  change (screen 0 dense0 && true) = true
  rw [good] <;> rfl

#check Binary73.F1E7.band0_0
#check Binary73.F1E7.band0_1
#check Binary73.F1E7.band0_2
#check Binary73.F1E7.band0_3
#check Binary73.F1E7.band0_4
#check Binary73.F1E7.band0_5
#check Binary73.F1E7.band0_6
#check Binary73.F1E7.band0_7
#check Binary73.F1E7.group0

#print axioms Binary73.F1E7.band0_0
#print axioms Binary73.F1E7.band0_1
#print axioms Binary73.F1E7.band0_2
#print axioms Binary73.F1E7.band0_3
#print axioms Binary73.F1E7.band0_4
#print axioms Binary73.F1E7.band0_5
#print axioms Binary73.F1E7.band0_6
#print axioms Binary73.F1E7.band0_7
#print axioms Binary73.F1E7.group0

end Binary73.F1E7
