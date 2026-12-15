import Binary73.E5Bands118
import Binary73.E5Check118
import Binary73.F1Tables113
import Binary73.E5TableE118

namespace Binary73.E5T3
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem scan4_0_012 : groupOK es012 fs4_0 = true := by decide +kernel
theorem scan4_0_024 : groupOK es024 fs4_0 = true := by decide +kernel
theorem scan4_1_012 : groupOK es012 fs4_1 = true := by decide +kernel
theorem scan4_1_024 : groupOK es024 fs4_1 = true := by decide +kernel
theorem scan4_2_012 : groupOK es012 fs4_2 = true := by decide +kernel
theorem scan4_2_024 : groupOK es024 fs4_2 = true := by decide +kernel
theorem scan4_3_012 : groupOK es012 fs4_3 = true := by decide +kernel
theorem scan4_3_024 : groupOK es024 fs4_3 = true := by decide +kernel
theorem scan4_4_012 : groupOK es012 fs4_4 = true := by decide +kernel
theorem scan4_4_024 : groupOK es024 fs4_4 = true := by decide +kernel
theorem scan4_5_012 : groupOK es012 fs4_5 = true := by decide +kernel
theorem scan4_5_024 : groupOK es024 fs4_5 = true := by decide +kernel
theorem scan4_6_012 : groupOK es012 fs4_6 = true := by decide +kernel
theorem scan4_6_024 : groupOK es024 fs4_6 = true := by decide +kernel
theorem scan4_7_012 : groupOK es012 fs4_7 = true := by decide +kernel
theorem scan4_7_024 : groupOK es024 fs4_7 = true := by decide +kernel
theorem scan4_8_012 : groupOK es012 fs4_8 = true := by decide +kernel
theorem scan4_8_024 : groupOK es024 fs4_8 = true := by decide +kernel

theorem band4 : BandOK Binary73.F1E7.bs4 := by
  refine join_chunks tab4 ?_
  intro fs mem
  simp only [bunch4,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨scan4_0_012,scan4_0_024⟩
  · exact ⟨scan4_1_012,scan4_1_024⟩
  · exact ⟨scan4_2_012,scan4_2_024⟩
  · exact ⟨scan4_3_012,scan4_3_024⟩
  · exact ⟨scan4_4_012,scan4_4_024⟩
  · exact ⟨scan4_5_012,scan4_5_024⟩
  · exact ⟨scan4_6_012,scan4_6_024⟩
  · exact ⟨scan4_7_012,scan4_7_024⟩
  · exact ⟨scan4_8_012,scan4_8_024⟩

#check Binary73.E5T3.scan4_0_012
#check Binary73.E5T3.scan4_0_024
#check Binary73.E5T3.scan4_1_012
#check Binary73.E5T3.scan4_1_024
#check Binary73.E5T3.scan4_2_012
#check Binary73.E5T3.scan4_2_024
#check Binary73.E5T3.scan4_3_012
#check Binary73.E5T3.scan4_3_024
#check Binary73.E5T3.scan4_4_012
#check Binary73.E5T3.scan4_4_024
#check Binary73.E5T3.scan4_5_012
#check Binary73.E5T3.scan4_5_024
#check Binary73.E5T3.scan4_6_012
#check Binary73.E5T3.scan4_6_024
#check Binary73.E5T3.scan4_7_012
#check Binary73.E5T3.scan4_7_024
#check Binary73.E5T3.scan4_8_012
#check Binary73.E5T3.scan4_8_024
#check Binary73.E5T3.band4

#print axioms Binary73.E5T3.scan4_0_012
#print axioms Binary73.E5T3.scan4_0_024
#print axioms Binary73.E5T3.scan4_1_012
#print axioms Binary73.E5T3.scan4_1_024
#print axioms Binary73.E5T3.scan4_2_012
#print axioms Binary73.E5T3.scan4_2_024
#print axioms Binary73.E5T3.scan4_3_012
#print axioms Binary73.E5T3.scan4_3_024
#print axioms Binary73.E5T3.scan4_4_012
#print axioms Binary73.E5T3.scan4_4_024
#print axioms Binary73.E5T3.scan4_5_012
#print axioms Binary73.E5T3.scan4_5_024
#print axioms Binary73.E5T3.scan4_6_012
#print axioms Binary73.E5T3.scan4_6_024
#print axioms Binary73.E5T3.scan4_7_012
#print axioms Binary73.E5T3.scan4_7_024
#print axioms Binary73.E5T3.scan4_8_012
#print axioms Binary73.E5T3.scan4_8_024
#print axioms Binary73.E5T3.band4

end Binary73.E5T3
