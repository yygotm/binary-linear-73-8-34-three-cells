import Binary73.E5Bands118
import Binary73.E5Check118
import Binary73.F1Tables113
import Binary73.E5TableB118

namespace Binary73.E5T3
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem scan1_0_012 : groupOK es012 fs1_0 = true := by decide +kernel
theorem scan1_0_024 : groupOK es024 fs1_0 = true := by decide +kernel
theorem scan1_1_012 : groupOK es012 fs1_1 = true := by decide +kernel
theorem scan1_1_024 : groupOK es024 fs1_1 = true := by decide +kernel
theorem scan1_2_012 : groupOK es012 fs1_2 = true := by decide +kernel
theorem scan1_2_024 : groupOK es024 fs1_2 = true := by decide +kernel
theorem scan1_3_012 : groupOK es012 fs1_3 = true := by decide +kernel
theorem scan1_3_024 : groupOK es024 fs1_3 = true := by decide +kernel
theorem scan1_4_012 : groupOK es012 fs1_4 = true := by decide +kernel
theorem scan1_4_024 : groupOK es024 fs1_4 = true := by decide +kernel
theorem scan1_5_012 : groupOK es012 fs1_5 = true := by decide +kernel
theorem scan1_5_024 : groupOK es024 fs1_5 = true := by decide +kernel
theorem scan1_6_012 : groupOK es012 fs1_6 = true := by decide +kernel
theorem scan1_6_024 : groupOK es024 fs1_6 = true := by decide +kernel
theorem scan1_7_012 : groupOK es012 fs1_7 = true := by decide +kernel
theorem scan1_7_024 : groupOK es024 fs1_7 = true := by decide +kernel
theorem scan1_8_012 : groupOK es012 fs1_8 = true := by decide +kernel
theorem scan1_8_024 : groupOK es024 fs1_8 = true := by decide +kernel
theorem scan1_9_012 : groupOK es012 fs1_9 = true := by decide +kernel
theorem scan1_9_024 : groupOK es024 fs1_9 = true := by decide +kernel
theorem scan1_10_012 : groupOK es012 fs1_10 = true := by decide +kernel
theorem scan1_10_024 : groupOK es024 fs1_10 = true := by decide +kernel
theorem scan1_11_012 : groupOK es012 fs1_11 = true := by decide +kernel
theorem scan1_11_024 : groupOK es024 fs1_11 = true := by decide +kernel
theorem scan1_12_012 : groupOK es012 fs1_12 = true := by decide +kernel
theorem scan1_12_024 : groupOK es024 fs1_12 = true := by decide +kernel

theorem band1 : BandOK Binary73.F1E7.bs1 := by
  refine join_chunks tab1 ?_
  intro fs mem
  simp only [bunch1,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨scan1_0_012,scan1_0_024⟩
  · exact ⟨scan1_1_012,scan1_1_024⟩
  · exact ⟨scan1_2_012,scan1_2_024⟩
  · exact ⟨scan1_3_012,scan1_3_024⟩
  · exact ⟨scan1_4_012,scan1_4_024⟩
  · exact ⟨scan1_5_012,scan1_5_024⟩
  · exact ⟨scan1_6_012,scan1_6_024⟩
  · exact ⟨scan1_7_012,scan1_7_024⟩
  · exact ⟨scan1_8_012,scan1_8_024⟩
  · exact ⟨scan1_9_012,scan1_9_024⟩
  · exact ⟨scan1_10_012,scan1_10_024⟩
  · exact ⟨scan1_11_012,scan1_11_024⟩
  · exact ⟨scan1_12_012,scan1_12_024⟩

#check Binary73.E5T3.scan1_0_012
#check Binary73.E5T3.scan1_0_024
#check Binary73.E5T3.scan1_1_012
#check Binary73.E5T3.scan1_1_024
#check Binary73.E5T3.scan1_2_012
#check Binary73.E5T3.scan1_2_024
#check Binary73.E5T3.scan1_3_012
#check Binary73.E5T3.scan1_3_024
#check Binary73.E5T3.scan1_4_012
#check Binary73.E5T3.scan1_4_024
#check Binary73.E5T3.scan1_5_012
#check Binary73.E5T3.scan1_5_024
#check Binary73.E5T3.scan1_6_012
#check Binary73.E5T3.scan1_6_024
#check Binary73.E5T3.scan1_7_012
#check Binary73.E5T3.scan1_7_024
#check Binary73.E5T3.scan1_8_012
#check Binary73.E5T3.scan1_8_024
#check Binary73.E5T3.scan1_9_012
#check Binary73.E5T3.scan1_9_024
#check Binary73.E5T3.scan1_10_012
#check Binary73.E5T3.scan1_10_024
#check Binary73.E5T3.scan1_11_012
#check Binary73.E5T3.scan1_11_024
#check Binary73.E5T3.scan1_12_012
#check Binary73.E5T3.scan1_12_024
#check Binary73.E5T3.band1

#print axioms Binary73.E5T3.scan1_0_012
#print axioms Binary73.E5T3.scan1_0_024
#print axioms Binary73.E5T3.scan1_1_012
#print axioms Binary73.E5T3.scan1_1_024
#print axioms Binary73.E5T3.scan1_2_012
#print axioms Binary73.E5T3.scan1_2_024
#print axioms Binary73.E5T3.scan1_3_012
#print axioms Binary73.E5T3.scan1_3_024
#print axioms Binary73.E5T3.scan1_4_012
#print axioms Binary73.E5T3.scan1_4_024
#print axioms Binary73.E5T3.scan1_5_012
#print axioms Binary73.E5T3.scan1_5_024
#print axioms Binary73.E5T3.scan1_6_012
#print axioms Binary73.E5T3.scan1_6_024
#print axioms Binary73.E5T3.scan1_7_012
#print axioms Binary73.E5T3.scan1_7_024
#print axioms Binary73.E5T3.scan1_8_012
#print axioms Binary73.E5T3.scan1_8_024
#print axioms Binary73.E5T3.scan1_9_012
#print axioms Binary73.E5T3.scan1_9_024
#print axioms Binary73.E5T3.scan1_10_012
#print axioms Binary73.E5T3.scan1_10_024
#print axioms Binary73.E5T3.scan1_11_012
#print axioms Binary73.E5T3.scan1_11_024
#print axioms Binary73.E5T3.scan1_12_012
#print axioms Binary73.E5T3.scan1_12_024
#print axioms Binary73.E5T3.band1

end Binary73.E5T3
