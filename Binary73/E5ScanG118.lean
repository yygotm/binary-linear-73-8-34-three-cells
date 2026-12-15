import Binary73.E5Bands118
import Binary73.E5Check118
import Binary73.F1Tables113
import Binary73.E5TableG118

namespace Binary73.E5T3
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem scan6_0_012 : groupOK es012 fs6_0 = true := by decide +kernel
theorem scan6_0_024 : groupOK es024 fs6_0 = true := by decide +kernel
theorem scan6_1_012 : groupOK es012 fs6_1 = true := by decide +kernel
theorem scan6_1_024 : groupOK es024 fs6_1 = true := by decide +kernel
theorem scan6_2_012 : groupOK es012 fs6_2 = true := by decide +kernel
theorem scan6_2_024 : groupOK es024 fs6_2 = true := by decide +kernel
theorem scan6_3_012 : groupOK es012 fs6_3 = true := by decide +kernel
theorem scan6_3_024 : groupOK es024 fs6_3 = true := by decide +kernel
theorem scan6_4_012 : groupOK es012 fs6_4 = true := by decide +kernel
theorem scan6_4_024 : groupOK es024 fs6_4 = true := by decide +kernel
theorem scan6_5_012 : groupOK es012 fs6_5 = true := by decide +kernel
theorem scan6_5_024 : groupOK es024 fs6_5 = true := by decide +kernel
theorem scan6_6_012 : groupOK es012 fs6_6 = true := by decide +kernel
theorem scan6_6_024 : groupOK es024 fs6_6 = true := by decide +kernel
theorem scan6_7_012 : groupOK es012 fs6_7 = true := by decide +kernel
theorem scan6_7_024 : groupOK es024 fs6_7 = true := by decide +kernel
theorem scan6_8_012 : groupOK es012 fs6_8 = true := by decide +kernel
theorem scan6_8_024 : groupOK es024 fs6_8 = true := by decide +kernel
theorem scan6_9_012 : groupOK es012 fs6_9 = true := by decide +kernel
theorem scan6_9_024 : groupOK es024 fs6_9 = true := by decide +kernel
theorem scan6_10_012 : groupOK es012 fs6_10 = true := by decide +kernel
theorem scan6_10_024 : groupOK es024 fs6_10 = true := by decide +kernel
theorem scan6_11_012 : groupOK es012 fs6_11 = true := by decide +kernel
theorem scan6_11_024 : groupOK es024 fs6_11 = true := by decide +kernel
theorem scan6_12_012 : groupOK es012 fs6_12 = true := by decide +kernel
theorem scan6_12_024 : groupOK es024 fs6_12 = true := by decide +kernel

theorem band6 : BandOK Binary73.F1E7.bs6 := by
  refine join_chunks tab6 ?_
  intro fs mem
  simp only [bunch6,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨scan6_0_012,scan6_0_024⟩
  · exact ⟨scan6_1_012,scan6_1_024⟩
  · exact ⟨scan6_2_012,scan6_2_024⟩
  · exact ⟨scan6_3_012,scan6_3_024⟩
  · exact ⟨scan6_4_012,scan6_4_024⟩
  · exact ⟨scan6_5_012,scan6_5_024⟩
  · exact ⟨scan6_6_012,scan6_6_024⟩
  · exact ⟨scan6_7_012,scan6_7_024⟩
  · exact ⟨scan6_8_012,scan6_8_024⟩
  · exact ⟨scan6_9_012,scan6_9_024⟩
  · exact ⟨scan6_10_012,scan6_10_024⟩
  · exact ⟨scan6_11_012,scan6_11_024⟩
  · exact ⟨scan6_12_012,scan6_12_024⟩

#check Binary73.E5T3.scan6_0_012
#check Binary73.E5T3.scan6_0_024
#check Binary73.E5T3.scan6_1_012
#check Binary73.E5T3.scan6_1_024
#check Binary73.E5T3.scan6_2_012
#check Binary73.E5T3.scan6_2_024
#check Binary73.E5T3.scan6_3_012
#check Binary73.E5T3.scan6_3_024
#check Binary73.E5T3.scan6_4_012
#check Binary73.E5T3.scan6_4_024
#check Binary73.E5T3.scan6_5_012
#check Binary73.E5T3.scan6_5_024
#check Binary73.E5T3.scan6_6_012
#check Binary73.E5T3.scan6_6_024
#check Binary73.E5T3.scan6_7_012
#check Binary73.E5T3.scan6_7_024
#check Binary73.E5T3.scan6_8_012
#check Binary73.E5T3.scan6_8_024
#check Binary73.E5T3.scan6_9_012
#check Binary73.E5T3.scan6_9_024
#check Binary73.E5T3.scan6_10_012
#check Binary73.E5T3.scan6_10_024
#check Binary73.E5T3.scan6_11_012
#check Binary73.E5T3.scan6_11_024
#check Binary73.E5T3.scan6_12_012
#check Binary73.E5T3.scan6_12_024
#check Binary73.E5T3.band6

#print axioms Binary73.E5T3.scan6_0_012
#print axioms Binary73.E5T3.scan6_0_024
#print axioms Binary73.E5T3.scan6_1_012
#print axioms Binary73.E5T3.scan6_1_024
#print axioms Binary73.E5T3.scan6_2_012
#print axioms Binary73.E5T3.scan6_2_024
#print axioms Binary73.E5T3.scan6_3_012
#print axioms Binary73.E5T3.scan6_3_024
#print axioms Binary73.E5T3.scan6_4_012
#print axioms Binary73.E5T3.scan6_4_024
#print axioms Binary73.E5T3.scan6_5_012
#print axioms Binary73.E5T3.scan6_5_024
#print axioms Binary73.E5T3.scan6_6_012
#print axioms Binary73.E5T3.scan6_6_024
#print axioms Binary73.E5T3.scan6_7_012
#print axioms Binary73.E5T3.scan6_7_024
#print axioms Binary73.E5T3.scan6_8_012
#print axioms Binary73.E5T3.scan6_8_024
#print axioms Binary73.E5T3.scan6_9_012
#print axioms Binary73.E5T3.scan6_9_024
#print axioms Binary73.E5T3.scan6_10_012
#print axioms Binary73.E5T3.scan6_10_024
#print axioms Binary73.E5T3.scan6_11_012
#print axioms Binary73.E5T3.scan6_11_024
#print axioms Binary73.E5T3.scan6_12_012
#print axioms Binary73.E5T3.scan6_12_024
#print axioms Binary73.E5T3.band6

end Binary73.E5T3
