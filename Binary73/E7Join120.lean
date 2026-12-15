import Binary73.E7Check120
import Binary73.F1Tables113
import Binary73.E5TableA118
import Binary73.E5TableB118
import Binary73.E5TableC118
import Binary73.E5TableD118
import Binary73.E5TableE118
import Binary73.E5TableF118
import Binary73.E5TableG118
import Binary73.E5TableH118
import Binary73.E7ScanAL120
import Binary73.E7ScanAR120
import Binary73.E7ScanBL120
import Binary73.E7ScanBR120
import Binary73.E7ScanCL120
import Binary73.E7ScanCR120
import Binary73.E7ScanDL120
import Binary73.E7ScanDR120
import Binary73.E7ScanEL120
import Binary73.E7ScanER120
import Binary73.E7ScanFL120
import Binary73.E7ScanFR120
import Binary73.E7ScanGL120
import Binary73.E7ScanGR120
import Binary73.E7ScanHL120
import Binary73.E7ScanHR120

namespace Binary73.E7T1
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem band0 : BandOK Binary73.F1E7.bs0 := by
  refine join_chunks Binary73.E5T3.tab0 ?_
  intro fs mem
  simp only [Binary73.E5T3.bunch0,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact group0_0
  · exact group0_1
  · exact group0_2
  · exact group0_3
  · exact group0_4
  · exact group0_5
  · exact group0_6
  · exact group0_7
  · exact group0_8
  · exact group0_9
  · exact group0_10
theorem band1 : BandOK Binary73.F1E7.bs1 := by
  refine join_chunks Binary73.E5T3.tab1 ?_
  intro fs mem
  simp only [Binary73.E5T3.bunch1,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact group1_0
  · exact group1_1
  · exact group1_2
  · exact group1_3
  · exact group1_4
  · exact group1_5
  · exact group1_6
  · exact group1_7
  · exact group1_8
  · exact group1_9
  · exact group1_10
  · exact group1_11
  · exact group1_12
theorem band2 : BandOK Binary73.F1E7.bs2 := by
  refine join_chunks Binary73.E5T3.tab2 ?_
  intro fs mem
  simp only [Binary73.E5T3.bunch2,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact group2_0
  · exact group2_1
  · exact group2_2
  · exact group2_3
  · exact group2_4
  · exact group2_5
  · exact group2_6
  · exact group2_7
theorem band3 : BandOK Binary73.F1E7.bs3 := by
  refine join_chunks Binary73.E5T3.tab3 ?_
  intro fs mem
  simp only [Binary73.E5T3.bunch3,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact group3_0
  · exact group3_1
  · exact group3_2
  · exact group3_3
  · exact group3_4
  · exact group3_5
  · exact group3_6
  · exact group3_7
  · exact group3_8
theorem band4 : BandOK Binary73.F1E7.bs4 := by
  refine join_chunks Binary73.E5T3.tab4 ?_
  intro fs mem
  simp only [Binary73.E5T3.bunch4,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact group4_0
  · exact group4_1
  · exact group4_2
  · exact group4_3
  · exact group4_4
  · exact group4_5
  · exact group4_6
  · exact group4_7
  · exact group4_8
theorem band5 : BandOK Binary73.F1E7.bs5 := by
  refine join_chunks Binary73.E5T3.tab5 ?_
  intro fs mem
  simp only [Binary73.E5T3.bunch5,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact group5_0
  · exact group5_1
  · exact group5_2
  · exact group5_3
  · exact group5_4
  · exact group5_5
  · exact group5_6
  · exact group5_7
  · exact group5_8
theorem band6 : BandOK Binary73.F1E7.bs6 := by
  refine join_chunks Binary73.E5T3.tab6 ?_
  intro fs mem
  simp only [Binary73.E5T3.bunch6,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact group6_0
  · exact group6_1
  · exact group6_2
  · exact group6_3
  · exact group6_4
  · exact group6_5
  · exact group6_6
  · exact group6_7
  · exact group6_8
  · exact group6_9
  · exact group6_10
  · exact group6_11
  · exact group6_12
theorem band7 : BandOK Binary73.F1E7.bs7 := by
  refine join_chunks Binary73.E5T3.tab7 ?_
  intro fs mem
  simp only [Binary73.E5T3.bunch7,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact group7_0
  · exact group7_1
  · exact group7_2
  · exact group7_3
  · exact group7_4
  · exact group7_5
  · exact group7_6
  · exact group7_7
  · exact group7_8
  · exact group7_9
  · exact group7_10
  · exact group7_11
  · exact group7_12

#check Binary73.E7T1.band0
#check Binary73.E7T1.band1
#check Binary73.E7T1.band2
#check Binary73.E7T1.band3
#check Binary73.E7T1.band4
#check Binary73.E7T1.band5
#check Binary73.E7T1.band6
#check Binary73.E7T1.band7

#print axioms Binary73.E7T1.band0
#print axioms Binary73.E7T1.band1
#print axioms Binary73.E7T1.band2
#print axioms Binary73.E7T1.band3
#print axioms Binary73.E7T1.band4
#print axioms Binary73.E7T1.band5
#print axioms Binary73.E7T1.band6
#print axioms Binary73.E7T1.band7

end Binary73.E7T1
