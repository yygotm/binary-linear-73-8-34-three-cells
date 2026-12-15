import Binary73.F2Scan124_00_105
import Binary73.F2Scan124_01_105
import Binary73.F2Scan124_02_105
import Binary73.F2Scan124_03_105
import Binary73.F2Scan124_04_105
import Binary73.F2Witness124_00_105
import Binary73.F2Witness124_01_105
import Binary73.F2Witness124_02_105
import Binary73.F2Witness124_03_105
import Binary73.F2Witness124_04_105
import Binary73.F2Witness124_05_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem clear124 : Checked keys124 1 2 4 := by
  refine assemble_groups Binary73.F2E2.f1_exact ?_
  intro chunk mem
  simp only [Binary73.F2E2.groups1,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact group124_0
  · exact group124_1
  · exact group124_2
  · exact group124_3
  · exact group124_4
  · exact group124_5
  · exact group124_6
  · exact group124_7
  · exact group124_8
  · exact group124_9
  · exact group124_10
  · exact group124_11
  · exact group124_12
  · exact group124_13
  · exact group124_14
  · exact group124_15
  · exact group124_16
  · exact group124_17
  · exact group124_18
  · exact group124_19
  · exact group124_20
  · exact group124_21

theorem rootsFor124 (q : Binary73.F2E2.Key) (hq : q ∈ keys124) : Pass q := by
  unfold keys124 at hq
  obtain ⟨chunk,mem,member⟩ := List.mem_flatten.mp hq
  simp only [blocks124,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact pass124_0 q member
  · exact pass124_1 q member
  · exact pass124_2 q member
  · exact pass124_3 q member
  · exact pass124_4 q member
  · exact pass124_5 q member
  · exact pass124_6 q member
  · exact pass124_7 q member
  · exact pass124_8 q member
  · exact pass124_9 q member
  · exact pass124_10 q member
  · exact pass124_11 q member
  · exact pass124_12 q member
  · exact pass124_13 q member
  · exact pass124_14 q member
  · exact pass124_15 q member
  · exact pass124_16 q member
  · exact pass124_17 q member

#check clear124
#check rootsFor124
#print axioms clear124
#print axioms rootsFor124

end Binary73.F2E4
