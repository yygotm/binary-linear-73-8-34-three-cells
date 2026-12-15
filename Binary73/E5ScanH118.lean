import Binary73.E5Bands118
import Binary73.E5Check118
import Binary73.F1Tables113
import Binary73.E5TableH118

namespace Binary73.E5T3
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem scan7_0_012 : groupOK es012 fs7_0 = true := by decide +kernel
theorem scan7_0_024 : groupOK es024 fs7_0 = true := by decide +kernel
theorem scan7_1_012 : groupOK es012 fs7_1 = true := by decide +kernel
theorem scan7_1_024 : groupOK es024 fs7_1 = true := by decide +kernel
theorem scan7_2_012 : groupOK es012 fs7_2 = true := by decide +kernel
theorem scan7_2_024 : groupOK es024 fs7_2 = true := by decide +kernel
theorem scan7_3_012 : groupOK es012 fs7_3 = true := by decide +kernel
theorem scan7_3_024 : groupOK es024 fs7_3 = true := by decide +kernel
theorem scan7_4_012 : groupOK es012 fs7_4 = true := by decide +kernel
theorem scan7_4_024 : groupOK es024 fs7_4 = true := by decide +kernel
theorem scan7_5_012 : groupOK es012 fs7_5 = true := by decide +kernel
theorem scan7_5_024 : groupOK es024 fs7_5 = true := by decide +kernel
theorem scan7_6_012 : groupOK es012 fs7_6 = true := by decide +kernel
theorem scan7_6_024 : groupOK es024 fs7_6 = true := by decide +kernel
theorem scan7_7_012 : groupOK es012 fs7_7 = true := by decide +kernel
theorem scan7_7_024 : groupOK es024 fs7_7 = true := by decide +kernel
theorem scan7_8_012 : groupOK es012 fs7_8 = true := by decide +kernel
theorem scan7_8_024 : groupOK es024 fs7_8 = true := by decide +kernel
theorem scan7_9_012 : groupOK es012 fs7_9 = true := by decide +kernel
theorem scan7_9_024 : groupOK es024 fs7_9 = true := by decide +kernel
theorem scan7_10_012 : groupOK es012 fs7_10 = true := by decide +kernel
theorem scan7_10_024 : groupOK es024 fs7_10 = true := by decide +kernel
theorem scan7_11_012 : groupOK es012 fs7_11 = true := by decide +kernel
theorem scan7_11_024 : groupOK es024 fs7_11 = true := by decide +kernel
theorem scan7_12_012 : groupOK es012 fs7_12 = true := by decide +kernel
theorem scan7_12_024 : groupOK es024 fs7_12 = true := by decide +kernel

theorem band7 : BandOK Binary73.F1E7.bs7 := by
  refine join_chunks tab7 ?_
  intro fs mem
  simp only [bunch7,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨scan7_0_012,scan7_0_024⟩
  · exact ⟨scan7_1_012,scan7_1_024⟩
  · exact ⟨scan7_2_012,scan7_2_024⟩
  · exact ⟨scan7_3_012,scan7_3_024⟩
  · exact ⟨scan7_4_012,scan7_4_024⟩
  · exact ⟨scan7_5_012,scan7_5_024⟩
  · exact ⟨scan7_6_012,scan7_6_024⟩
  · exact ⟨scan7_7_012,scan7_7_024⟩
  · exact ⟨scan7_8_012,scan7_8_024⟩
  · exact ⟨scan7_9_012,scan7_9_024⟩
  · exact ⟨scan7_10_012,scan7_10_024⟩
  · exact ⟨scan7_11_012,scan7_11_024⟩
  · exact ⟨scan7_12_012,scan7_12_024⟩

#check Binary73.E5T3.scan7_0_012
#check Binary73.E5T3.scan7_0_024
#check Binary73.E5T3.scan7_1_012
#check Binary73.E5T3.scan7_1_024
#check Binary73.E5T3.scan7_2_012
#check Binary73.E5T3.scan7_2_024
#check Binary73.E5T3.scan7_3_012
#check Binary73.E5T3.scan7_3_024
#check Binary73.E5T3.scan7_4_012
#check Binary73.E5T3.scan7_4_024
#check Binary73.E5T3.scan7_5_012
#check Binary73.E5T3.scan7_5_024
#check Binary73.E5T3.scan7_6_012
#check Binary73.E5T3.scan7_6_024
#check Binary73.E5T3.scan7_7_012
#check Binary73.E5T3.scan7_7_024
#check Binary73.E5T3.scan7_8_012
#check Binary73.E5T3.scan7_8_024
#check Binary73.E5T3.scan7_9_012
#check Binary73.E5T3.scan7_9_024
#check Binary73.E5T3.scan7_10_012
#check Binary73.E5T3.scan7_10_024
#check Binary73.E5T3.scan7_11_012
#check Binary73.E5T3.scan7_11_024
#check Binary73.E5T3.scan7_12_012
#check Binary73.E5T3.scan7_12_024
#check Binary73.E5T3.band7

#print axioms Binary73.E5T3.scan7_0_012
#print axioms Binary73.E5T3.scan7_0_024
#print axioms Binary73.E5T3.scan7_1_012
#print axioms Binary73.E5T3.scan7_1_024
#print axioms Binary73.E5T3.scan7_2_012
#print axioms Binary73.E5T3.scan7_2_024
#print axioms Binary73.E5T3.scan7_3_012
#print axioms Binary73.E5T3.scan7_3_024
#print axioms Binary73.E5T3.scan7_4_012
#print axioms Binary73.E5T3.scan7_4_024
#print axioms Binary73.E5T3.scan7_5_012
#print axioms Binary73.E5T3.scan7_5_024
#print axioms Binary73.E5T3.scan7_6_012
#print axioms Binary73.E5T3.scan7_6_024
#print axioms Binary73.E5T3.scan7_7_012
#print axioms Binary73.E5T3.scan7_7_024
#print axioms Binary73.E5T3.scan7_8_012
#print axioms Binary73.E5T3.scan7_8_024
#print axioms Binary73.E5T3.scan7_9_012
#print axioms Binary73.E5T3.scan7_9_024
#print axioms Binary73.E5T3.scan7_10_012
#print axioms Binary73.E5T3.scan7_10_024
#print axioms Binary73.E5T3.scan7_11_012
#print axioms Binary73.E5T3.scan7_11_024
#print axioms Binary73.E5T3.scan7_12_012
#print axioms Binary73.E5T3.scan7_12_024
#print axioms Binary73.E5T3.band7

end Binary73.E5T3
