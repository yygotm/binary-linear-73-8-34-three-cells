import Binary73.E5Bands118
import Binary73.E5Check118
import Binary73.F1Tables113
import Binary73.E5TableD118

namespace Binary73.E5T3
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem scan3_0_012 : groupOK es012 fs3_0 = true := by decide +kernel
theorem scan3_0_024 : groupOK es024 fs3_0 = true := by decide +kernel
theorem scan3_1_012 : groupOK es012 fs3_1 = true := by decide +kernel
theorem scan3_1_024 : groupOK es024 fs3_1 = true := by decide +kernel
theorem scan3_2_012 : groupOK es012 fs3_2 = true := by decide +kernel
theorem scan3_2_024 : groupOK es024 fs3_2 = true := by decide +kernel
theorem scan3_3_012 : groupOK es012 fs3_3 = true := by decide +kernel
theorem scan3_3_024 : groupOK es024 fs3_3 = true := by decide +kernel
theorem scan3_4_012 : groupOK es012 fs3_4 = true := by decide +kernel
theorem scan3_4_024 : groupOK es024 fs3_4 = true := by decide +kernel
theorem scan3_5_012 : groupOK es012 fs3_5 = true := by decide +kernel
theorem scan3_5_024 : groupOK es024 fs3_5 = true := by decide +kernel
theorem scan3_6_012 : groupOK es012 fs3_6 = true := by decide +kernel
theorem scan3_6_024 : groupOK es024 fs3_6 = true := by decide +kernel
theorem scan3_7_012 : groupOK es012 fs3_7 = true := by decide +kernel
theorem scan3_7_024 : groupOK es024 fs3_7 = true := by decide +kernel
theorem scan3_8_012 : groupOK es012 fs3_8 = true := by decide +kernel
theorem scan3_8_024 : groupOK es024 fs3_8 = true := by decide +kernel

theorem band3 : BandOK Binary73.F1E7.bs3 := by
  refine join_chunks tab3 ?_
  intro fs mem
  simp only [bunch3,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨scan3_0_012,scan3_0_024⟩
  · exact ⟨scan3_1_012,scan3_1_024⟩
  · exact ⟨scan3_2_012,scan3_2_024⟩
  · exact ⟨scan3_3_012,scan3_3_024⟩
  · exact ⟨scan3_4_012,scan3_4_024⟩
  · exact ⟨scan3_5_012,scan3_5_024⟩
  · exact ⟨scan3_6_012,scan3_6_024⟩
  · exact ⟨scan3_7_012,scan3_7_024⟩
  · exact ⟨scan3_8_012,scan3_8_024⟩

#check Binary73.E5T3.scan3_0_012
#check Binary73.E5T3.scan3_0_024
#check Binary73.E5T3.scan3_1_012
#check Binary73.E5T3.scan3_1_024
#check Binary73.E5T3.scan3_2_012
#check Binary73.E5T3.scan3_2_024
#check Binary73.E5T3.scan3_3_012
#check Binary73.E5T3.scan3_3_024
#check Binary73.E5T3.scan3_4_012
#check Binary73.E5T3.scan3_4_024
#check Binary73.E5T3.scan3_5_012
#check Binary73.E5T3.scan3_5_024
#check Binary73.E5T3.scan3_6_012
#check Binary73.E5T3.scan3_6_024
#check Binary73.E5T3.scan3_7_012
#check Binary73.E5T3.scan3_7_024
#check Binary73.E5T3.scan3_8_012
#check Binary73.E5T3.scan3_8_024
#check Binary73.E5T3.band3

#print axioms Binary73.E5T3.scan3_0_012
#print axioms Binary73.E5T3.scan3_0_024
#print axioms Binary73.E5T3.scan3_1_012
#print axioms Binary73.E5T3.scan3_1_024
#print axioms Binary73.E5T3.scan3_2_012
#print axioms Binary73.E5T3.scan3_2_024
#print axioms Binary73.E5T3.scan3_3_012
#print axioms Binary73.E5T3.scan3_3_024
#print axioms Binary73.E5T3.scan3_4_012
#print axioms Binary73.E5T3.scan3_4_024
#print axioms Binary73.E5T3.scan3_5_012
#print axioms Binary73.E5T3.scan3_5_024
#print axioms Binary73.E5T3.scan3_6_012
#print axioms Binary73.E5T3.scan3_6_024
#print axioms Binary73.E5T3.scan3_7_012
#print axioms Binary73.E5T3.scan3_7_024
#print axioms Binary73.E5T3.scan3_8_012
#print axioms Binary73.E5T3.scan3_8_024
#print axioms Binary73.E5T3.band3

end Binary73.E5T3
