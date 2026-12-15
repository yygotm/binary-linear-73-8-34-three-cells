import Binary73.F2Scan215_00_105
import Binary73.F2Scan215_01_105
import Binary73.F2Scan215_02_105
import Binary73.F2Scan215_03_105
import Binary73.F2Scan215_04_105
import Binary73.F2Witness215_00_105
import Binary73.F2Witness215_01_105
import Binary73.F2Witness215_02_105
import Binary73.F2Witness215_03_105
import Binary73.F2Witness215_04_105
import Binary73.F2Witness215_05_105
import Binary73.F2Witness215_06_105
import Binary73.F2Witness215_07_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem clear215 : Checked keys215 2 1 5 := by
  refine assemble_groups Binary73.F2E2.f2_exact ?_
  intro chunk mem
  simp only [Binary73.F2E2.groups2,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact group215_0
  · exact group215_1
  · exact group215_2
  · exact group215_3
  · exact group215_4
  · exact group215_5
  · exact group215_6
  · exact group215_7
  · exact group215_8
  · exact group215_9
  · exact group215_10
  · exact group215_11
  · exact group215_12
  · exact group215_13
  · exact group215_14
  · exact group215_15
  · exact group215_16
  · exact group215_17

theorem rootsFor215 (q : Binary73.F2E2.Key) (hq : q ∈ keys215) : Pass q := by
  unfold keys215 at hq
  obtain ⟨chunk,mem,member⟩ := List.mem_flatten.mp hq
  simp only [blocks215,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact pass215_0 q member
  · exact pass215_1 q member
  · exact pass215_2 q member
  · exact pass215_3 q member
  · exact pass215_4 q member
  · exact pass215_5 q member
  · exact pass215_6 q member
  · exact pass215_7 q member
  · exact pass215_8 q member
  · exact pass215_9 q member
  · exact pass215_10 q member
  · exact pass215_11 q member
  · exact pass215_12 q member
  · exact pass215_13 q member
  · exact pass215_14 q member
  · exact pass215_15 q member
  · exact pass215_16 q member
  · exact pass215_17 q member
  · exact pass215_18 q member
  · exact pass215_19 q member
  · exact pass215_20 q member
  · exact pass215_21 q member
  · exact pass215_22 q member
  · exact pass215_23 q member

#check clear215
#check rootsFor215
#print axioms clear215
#print axioms rootsFor215

end Binary73.F2E4
