import Binary73.E5Bands118
import Binary73.E5Check118
import Binary73.F1Tables113
import Binary73.E5TableA118

namespace Binary73.E5T3
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem scan0_0_012 : groupOK es012 fs0_0 = true := by decide +kernel
theorem scan0_0_024 : groupOK es024 fs0_0 = true := by decide +kernel
theorem scan0_1_012 : groupOK es012 fs0_1 = true := by decide +kernel
theorem scan0_1_024 : groupOK es024 fs0_1 = true := by decide +kernel
theorem scan0_2_012 : groupOK es012 fs0_2 = true := by decide +kernel
theorem scan0_2_024 : groupOK es024 fs0_2 = true := by decide +kernel
theorem scan0_3_012 : groupOK es012 fs0_3 = true := by decide +kernel
theorem scan0_3_024 : groupOK es024 fs0_3 = true := by decide +kernel
theorem scan0_4_012 : groupOK es012 fs0_4 = true := by decide +kernel
theorem scan0_4_024 : groupOK es024 fs0_4 = true := by decide +kernel
theorem scan0_5_012 : groupOK es012 fs0_5 = true := by decide +kernel
theorem scan0_5_024 : groupOK es024 fs0_5 = true := by decide +kernel
theorem scan0_6_012 : groupOK es012 fs0_6 = true := by decide +kernel
theorem scan0_6_024 : groupOK es024 fs0_6 = true := by decide +kernel
theorem scan0_7_012 : groupOK es012 fs0_7 = true := by decide +kernel
theorem scan0_7_024 : groupOK es024 fs0_7 = true := by decide +kernel
theorem scan0_8_012 : groupOK es012 fs0_8 = true := by decide +kernel
theorem scan0_8_024 : groupOK es024 fs0_8 = true := by decide +kernel
theorem scan0_9_012 : groupOK es012 fs0_9 = true := by decide +kernel
theorem scan0_9_024 : groupOK es024 fs0_9 = true := by decide +kernel
theorem scan0_10_012 : groupOK es012 fs0_10 = true := by decide +kernel
theorem scan0_10_024 : groupOK es024 fs0_10 = true := by decide +kernel

theorem band0 : BandOK Binary73.F1E7.bs0 := by
  refine join_chunks tab0 ?_
  intro fs mem
  simp only [bunch0,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨scan0_0_012,scan0_0_024⟩
  · exact ⟨scan0_1_012,scan0_1_024⟩
  · exact ⟨scan0_2_012,scan0_2_024⟩
  · exact ⟨scan0_3_012,scan0_3_024⟩
  · exact ⟨scan0_4_012,scan0_4_024⟩
  · exact ⟨scan0_5_012,scan0_5_024⟩
  · exact ⟨scan0_6_012,scan0_6_024⟩
  · exact ⟨scan0_7_012,scan0_7_024⟩
  · exact ⟨scan0_8_012,scan0_8_024⟩
  · exact ⟨scan0_9_012,scan0_9_024⟩
  · exact ⟨scan0_10_012,scan0_10_024⟩

#check Binary73.E5T3.scan0_0_012
#check Binary73.E5T3.scan0_0_024
#check Binary73.E5T3.scan0_1_012
#check Binary73.E5T3.scan0_1_024
#check Binary73.E5T3.scan0_2_012
#check Binary73.E5T3.scan0_2_024
#check Binary73.E5T3.scan0_3_012
#check Binary73.E5T3.scan0_3_024
#check Binary73.E5T3.scan0_4_012
#check Binary73.E5T3.scan0_4_024
#check Binary73.E5T3.scan0_5_012
#check Binary73.E5T3.scan0_5_024
#check Binary73.E5T3.scan0_6_012
#check Binary73.E5T3.scan0_6_024
#check Binary73.E5T3.scan0_7_012
#check Binary73.E5T3.scan0_7_024
#check Binary73.E5T3.scan0_8_012
#check Binary73.E5T3.scan0_8_024
#check Binary73.E5T3.scan0_9_012
#check Binary73.E5T3.scan0_9_024
#check Binary73.E5T3.scan0_10_012
#check Binary73.E5T3.scan0_10_024
#check Binary73.E5T3.band0

#print axioms Binary73.E5T3.scan0_0_012
#print axioms Binary73.E5T3.scan0_0_024
#print axioms Binary73.E5T3.scan0_1_012
#print axioms Binary73.E5T3.scan0_1_024
#print axioms Binary73.E5T3.scan0_2_012
#print axioms Binary73.E5T3.scan0_2_024
#print axioms Binary73.E5T3.scan0_3_012
#print axioms Binary73.E5T3.scan0_3_024
#print axioms Binary73.E5T3.scan0_4_012
#print axioms Binary73.E5T3.scan0_4_024
#print axioms Binary73.E5T3.scan0_5_012
#print axioms Binary73.E5T3.scan0_5_024
#print axioms Binary73.E5T3.scan0_6_012
#print axioms Binary73.E5T3.scan0_6_024
#print axioms Binary73.E5T3.scan0_7_012
#print axioms Binary73.E5T3.scan0_7_024
#print axioms Binary73.E5T3.scan0_8_012
#print axioms Binary73.E5T3.scan0_8_024
#print axioms Binary73.E5T3.scan0_9_012
#print axioms Binary73.E5T3.scan0_9_024
#print axioms Binary73.E5T3.scan0_10_012
#print axioms Binary73.E5T3.scan0_10_024
#print axioms Binary73.E5T3.band0

end Binary73.E5T3
