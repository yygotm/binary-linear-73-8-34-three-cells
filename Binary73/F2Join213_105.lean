import Binary73.F2Scan213_00_105
import Binary73.F2Scan213_01_105
import Binary73.F2Scan213_02_105
import Binary73.F2Scan213_03_105
import Binary73.F2Scan213_04_105
import Binary73.F2Witness213_00_105
import Binary73.F2Witness213_01_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem clear213 : Checked keys213 2 1 3 := by
  refine assemble_groups Binary73.F2E2.f2_exact ?_
  intro chunk mem
  simp only [Binary73.F2E2.groups2,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact group213_0
  · exact group213_1
  · exact group213_2
  · exact group213_3
  · exact group213_4
  · exact group213_5
  · exact group213_6
  · exact group213_7
  · exact group213_8
  · exact group213_9
  · exact group213_10
  · exact group213_11
  · exact group213_12
  · exact group213_13
  · exact group213_14
  · exact group213_15
  · exact group213_16
  · exact group213_17

theorem rootsFor213 (q : Binary73.F2E2.Key) (hq : q ∈ keys213) : Pass q := by
  unfold keys213 at hq
  obtain ⟨chunk,mem,member⟩ := List.mem_flatten.mp hq
  simp only [blocks213,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact pass213_0 q member
  · exact pass213_1 q member
  · exact pass213_2 q member
  · exact pass213_3 q member
  · exact pass213_4 q member
  · exact pass213_5 q member

#check clear213
#check rootsFor213
#print axioms clear213
#print axioms rootsFor213

end Binary73.F2E4
