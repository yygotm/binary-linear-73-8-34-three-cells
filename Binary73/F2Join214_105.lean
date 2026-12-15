import Binary73.F2Scan214_00_105
import Binary73.F2Scan214_01_105
import Binary73.F2Scan214_02_105
import Binary73.F2Scan214_03_105
import Binary73.F2Scan214_04_105
import Binary73.F2Scan214_05_105
import Binary73.F2Witness214_00_105
import Binary73.F2Witness214_01_105
import Binary73.F2Witness214_02_105
import Binary73.F2Witness214_03_105
import Binary73.F2Witness214_04_105
import Binary73.F2Witness214_05_105
import Binary73.F2Witness214_06_105
import Binary73.F2Witness214_07_105
import Binary73.F2Witness214_08_105
import Binary73.F2Witness214_09_105
import Binary73.F2Witness214_10_105
import Binary73.F2Witness214_11_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem clear214 : Checked keys214 2 1 4 := by
  refine assemble_groups Binary73.F2E2.f2_exact ?_
  intro chunk mem
  simp only [Binary73.F2E2.groups2,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact group214_0
  · exact group214_1
  · exact group214_2
  · exact group214_3
  · exact group214_4
  · exact group214_5
  · exact group214_6
  · exact group214_7
  · exact group214_8
  · exact group214_9
  · exact group214_10
  · exact group214_11
  · exact group214_12
  · exact group214_13
  · exact group214_14
  · exact group214_15
  · exact group214_16
  · exact group214_17

theorem rootsFor214 (q : Binary73.F2E2.Key) (hq : q ∈ keys214) : Pass q := by
  unfold keys214 at hq
  obtain ⟨chunk,mem,member⟩ := List.mem_flatten.mp hq
  simp only [blocks214,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact pass214_0 q member
  · exact pass214_1 q member
  · exact pass214_2 q member
  · exact pass214_3 q member
  · exact pass214_4 q member
  · exact pass214_5 q member
  · exact pass214_6 q member
  · exact pass214_7 q member
  · exact pass214_8 q member
  · exact pass214_9 q member
  · exact pass214_10 q member
  · exact pass214_11 q member
  · exact pass214_12 q member
  · exact pass214_13 q member
  · exact pass214_14 q member
  · exact pass214_15 q member
  · exact pass214_16 q member
  · exact pass214_17 q member
  · exact pass214_18 q member
  · exact pass214_19 q member
  · exact pass214_20 q member
  · exact pass214_21 q member
  · exact pass214_22 q member
  · exact pass214_23 q member
  · exact pass214_24 q member
  · exact pass214_25 q member
  · exact pass214_26 q member
  · exact pass214_27 q member
  · exact pass214_28 q member
  · exact pass214_29 q member
  · exact pass214_30 q member
  · exact pass214_31 q member
  · exact pass214_32 q member
  · exact pass214_33 q member
  · exact pass214_34 q member
  · exact pass214_35 q member
  · exact pass214_36 q member

#check clear214
#check rootsFor214
#print axioms clear214
#print axioms rootsFor214

end Binary73.F2E4
