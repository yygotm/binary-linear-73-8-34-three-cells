import Binary73.E5Bands118
import Binary73.E5Check118
import Binary73.F1Tables113
import Binary73.E5TableC118

namespace Binary73.E5T3
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem scan2_0_012 : groupOK es012 fs2_0 = true := by decide +kernel
theorem scan2_0_024 : groupOK es024 fs2_0 = true := by decide +kernel
theorem scan2_1_012 : groupOK es012 fs2_1 = true := by decide +kernel
theorem scan2_1_024 : groupOK es024 fs2_1 = true := by decide +kernel
theorem scan2_2_012 : groupOK es012 fs2_2 = true := by decide +kernel
theorem scan2_2_024 : groupOK es024 fs2_2 = true := by decide +kernel
theorem scan2_3_012 : groupOK es012 fs2_3 = true := by decide +kernel
theorem scan2_3_024 : groupOK es024 fs2_3 = true := by decide +kernel
theorem scan2_4_012 : groupOK es012 fs2_4 = true := by decide +kernel
theorem scan2_4_024 : groupOK es024 fs2_4 = true := by decide +kernel
theorem scan2_5_012 : groupOK es012 fs2_5 = true := by decide +kernel
theorem scan2_5_024 : groupOK es024 fs2_5 = true := by decide +kernel
theorem scan2_6_012 : groupOK es012 fs2_6 = true := by decide +kernel
theorem scan2_6_024 : groupOK es024 fs2_6 = true := by decide +kernel
theorem scan2_7_012 : groupOK es012 fs2_7 = true := by decide +kernel
theorem scan2_7_024 : groupOK es024 fs2_7 = true := by decide +kernel

theorem band2 : BandOK Binary73.F1E7.bs2 := by
  refine join_chunks tab2 ?_
  intro fs mem
  simp only [bunch2,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨scan2_0_012,scan2_0_024⟩
  · exact ⟨scan2_1_012,scan2_1_024⟩
  · exact ⟨scan2_2_012,scan2_2_024⟩
  · exact ⟨scan2_3_012,scan2_3_024⟩
  · exact ⟨scan2_4_012,scan2_4_024⟩
  · exact ⟨scan2_5_012,scan2_5_024⟩
  · exact ⟨scan2_6_012,scan2_6_024⟩
  · exact ⟨scan2_7_012,scan2_7_024⟩

#check Binary73.E5T3.scan2_0_012
#check Binary73.E5T3.scan2_0_024
#check Binary73.E5T3.scan2_1_012
#check Binary73.E5T3.scan2_1_024
#check Binary73.E5T3.scan2_2_012
#check Binary73.E5T3.scan2_2_024
#check Binary73.E5T3.scan2_3_012
#check Binary73.E5T3.scan2_3_024
#check Binary73.E5T3.scan2_4_012
#check Binary73.E5T3.scan2_4_024
#check Binary73.E5T3.scan2_5_012
#check Binary73.E5T3.scan2_5_024
#check Binary73.E5T3.scan2_6_012
#check Binary73.E5T3.scan2_6_024
#check Binary73.E5T3.scan2_7_012
#check Binary73.E5T3.scan2_7_024
#check Binary73.E5T3.band2

#print axioms Binary73.E5T3.scan2_0_012
#print axioms Binary73.E5T3.scan2_0_024
#print axioms Binary73.E5T3.scan2_1_012
#print axioms Binary73.E5T3.scan2_1_024
#print axioms Binary73.E5T3.scan2_2_012
#print axioms Binary73.E5T3.scan2_2_024
#print axioms Binary73.E5T3.scan2_3_012
#print axioms Binary73.E5T3.scan2_3_024
#print axioms Binary73.E5T3.scan2_4_012
#print axioms Binary73.E5T3.scan2_4_024
#print axioms Binary73.E5T3.scan2_5_012
#print axioms Binary73.E5T3.scan2_5_024
#print axioms Binary73.E5T3.scan2_6_012
#print axioms Binary73.E5T3.scan2_6_024
#print axioms Binary73.E5T3.scan2_7_012
#print axioms Binary73.E5T3.scan2_7_024
#print axioms Binary73.E5T3.band2

end Binary73.E5T3
