import Binary73.F2Scan246_00_105
import Binary73.F2Scan246_01_105
import Binary73.F2Scan246_02_105
import Binary73.F2Scan246_03_105
import Binary73.F2Scan246_04_105
import Binary73.F2Witness246_00_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem clear246 : Checked keys246 2 4 6 := by
  refine assemble_groups Binary73.F2E2.f2_exact ?_
  intro chunk mem
  simp only [Binary73.F2E2.groups2,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact group246_0
  · exact group246_1
  · exact group246_2
  · exact group246_3
  · exact group246_4
  · exact group246_5
  · exact group246_6
  · exact group246_7
  · exact group246_8
  · exact group246_9
  · exact group246_10
  · exact group246_11
  · exact group246_12
  · exact group246_13
  · exact group246_14
  · exact group246_15
  · exact group246_16
  · exact group246_17

theorem rootsFor246 (q : Binary73.F2E2.Key) (hq : q ∈ keys246) : Pass q := by
  unfold keys246 at hq
  obtain ⟨chunk,mem,member⟩ := List.mem_flatten.mp hq
  simp only [blocks246,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact pass246_0 q member
  · exact pass246_1 q member

#check clear246
#check rootsFor246
#print axioms clear246
#print axioms rootsFor246

end Binary73.F2E4
