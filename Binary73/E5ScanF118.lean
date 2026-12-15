import Binary73.E5Bands118
import Binary73.E5Check118
import Binary73.F1Tables113
import Binary73.E5TableF118

namespace Binary73.E5T3
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem scan5_0_012 : groupOK es012 fs5_0 = true := by decide +kernel
theorem scan5_0_024 : groupOK es024 fs5_0 = true := by decide +kernel
theorem scan5_1_012 : groupOK es012 fs5_1 = true := by decide +kernel
theorem scan5_1_024 : groupOK es024 fs5_1 = true := by decide +kernel
theorem scan5_2_012 : groupOK es012 fs5_2 = true := by decide +kernel
theorem scan5_2_024 : groupOK es024 fs5_2 = true := by decide +kernel
theorem scan5_3_012 : groupOK es012 fs5_3 = true := by decide +kernel
theorem scan5_3_024 : groupOK es024 fs5_3 = true := by decide +kernel
theorem scan5_4_012 : groupOK es012 fs5_4 = true := by decide +kernel
theorem scan5_4_024 : groupOK es024 fs5_4 = true := by decide +kernel
theorem scan5_5_012 : groupOK es012 fs5_5 = true := by decide +kernel
theorem scan5_5_024 : groupOK es024 fs5_5 = true := by decide +kernel
theorem scan5_6_012 : groupOK es012 fs5_6 = true := by decide +kernel
theorem scan5_6_024 : groupOK es024 fs5_6 = true := by decide +kernel
theorem scan5_7_012 : groupOK es012 fs5_7 = true := by decide +kernel
theorem scan5_7_024 : groupOK es024 fs5_7 = true := by decide +kernel
theorem scan5_8_012 : groupOK es012 fs5_8 = true := by decide +kernel
theorem scan5_8_024 : groupOK es024 fs5_8 = true := by decide +kernel

theorem band5 : BandOK Binary73.F1E7.bs5 := by
  refine join_chunks tab5 ?_
  intro fs mem
  simp only [bunch5,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨scan5_0_012,scan5_0_024⟩
  · exact ⟨scan5_1_012,scan5_1_024⟩
  · exact ⟨scan5_2_012,scan5_2_024⟩
  · exact ⟨scan5_3_012,scan5_3_024⟩
  · exact ⟨scan5_4_012,scan5_4_024⟩
  · exact ⟨scan5_5_012,scan5_5_024⟩
  · exact ⟨scan5_6_012,scan5_6_024⟩
  · exact ⟨scan5_7_012,scan5_7_024⟩
  · exact ⟨scan5_8_012,scan5_8_024⟩

#check Binary73.E5T3.scan5_0_012
#check Binary73.E5T3.scan5_0_024
#check Binary73.E5T3.scan5_1_012
#check Binary73.E5T3.scan5_1_024
#check Binary73.E5T3.scan5_2_012
#check Binary73.E5T3.scan5_2_024
#check Binary73.E5T3.scan5_3_012
#check Binary73.E5T3.scan5_3_024
#check Binary73.E5T3.scan5_4_012
#check Binary73.E5T3.scan5_4_024
#check Binary73.E5T3.scan5_5_012
#check Binary73.E5T3.scan5_5_024
#check Binary73.E5T3.scan5_6_012
#check Binary73.E5T3.scan5_6_024
#check Binary73.E5T3.scan5_7_012
#check Binary73.E5T3.scan5_7_024
#check Binary73.E5T3.scan5_8_012
#check Binary73.E5T3.scan5_8_024
#check Binary73.E5T3.band5

#print axioms Binary73.E5T3.scan5_0_012
#print axioms Binary73.E5T3.scan5_0_024
#print axioms Binary73.E5T3.scan5_1_012
#print axioms Binary73.E5T3.scan5_1_024
#print axioms Binary73.E5T3.scan5_2_012
#print axioms Binary73.E5T3.scan5_2_024
#print axioms Binary73.E5T3.scan5_3_012
#print axioms Binary73.E5T3.scan5_3_024
#print axioms Binary73.E5T3.scan5_4_012
#print axioms Binary73.E5T3.scan5_4_024
#print axioms Binary73.E5T3.scan5_5_012
#print axioms Binary73.E5T3.scan5_5_024
#print axioms Binary73.E5T3.scan5_6_012
#print axioms Binary73.E5T3.scan5_6_024
#print axioms Binary73.E5T3.scan5_7_012
#print axioms Binary73.E5T3.scan5_7_024
#print axioms Binary73.E5T3.scan5_8_012
#print axioms Binary73.E5T3.scan5_8_024
#print axioms Binary73.E5T3.band5

end Binary73.E5T3
