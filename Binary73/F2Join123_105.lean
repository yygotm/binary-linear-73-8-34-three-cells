import Binary73.F2Scan123_00_105
import Binary73.F2Scan123_01_105
import Binary73.F2Scan123_02_105
import Binary73.F2Scan123_03_105
import Binary73.F2Scan123_04_105
import Binary73.F2Scan123_05_105
import Binary73.F2Witness123_00_105
import Binary73.F2Witness123_01_105
import Binary73.F2Witness123_02_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem clear123 : Checked keys123 1 2 3 := by
  refine assemble_groups Binary73.F2E2.f1_exact ?_
  intro chunk mem
  simp only [Binary73.F2E2.groups1,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact group123_0
  · exact group123_1
  · exact group123_2
  · exact group123_3
  · exact group123_4
  · exact group123_5
  · exact group123_6
  · exact group123_7
  · exact group123_8
  · exact group123_9
  · exact group123_10
  · exact group123_11
  · exact group123_12
  · exact group123_13
  · exact group123_14
  · exact group123_15
  · exact group123_16
  · exact group123_17
  · exact group123_18
  · exact group123_19
  · exact group123_20
  · exact group123_21

theorem rootsFor123 (q : Binary73.F2E2.Key) (hq : q ∈ keys123) : Pass q := by
  unfold keys123 at hq
  obtain ⟨chunk,mem,member⟩ := List.mem_flatten.mp hq
  simp only [blocks123,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact pass123_0 q member
  · exact pass123_1 q member
  · exact pass123_2 q member
  · exact pass123_3 q member
  · exact pass123_4 q member
  · exact pass123_5 q member
  · exact pass123_6 q member

#check clear123
#check rootsFor123
#print axioms clear123
#print axioms rootsFor123

end Binary73.F2E4
