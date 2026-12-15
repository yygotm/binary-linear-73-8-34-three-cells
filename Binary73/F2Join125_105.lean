import Binary73.F2Scan125_00_105
import Binary73.F2Scan125_01_105
import Binary73.F2Scan125_02_105
import Binary73.F2Scan125_03_105
import Binary73.F2Scan125_04_105
import Binary73.F2Witness125_00_105
import Binary73.F2Witness125_01_105
import Binary73.F2Witness125_02_105
import Binary73.F2Witness125_03_105
import Binary73.F2Witness125_04_105
import Binary73.F2Witness125_05_105
import Binary73.F2Witness125_06_105
import Binary73.F2Witness125_07_105
import Binary73.F2Witness125_08_105
import Binary73.F2Witness125_09_105
import Binary73.F2Witness125_10_105
import Binary73.F2Witness125_11_105
import Binary73.F2Witness125_12_105
import Binary73.F2Witness125_13_105
import Binary73.F2Witness125_14_105
import Binary73.F2Witness125_15_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem clear125 : Checked keys125 1 2 5 := by
  refine assemble_groups Binary73.F2E2.f1_exact ?_
  intro chunk mem
  simp only [Binary73.F2E2.groups1,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact group125_0
  · exact group125_1
  · exact group125_2
  · exact group125_3
  · exact group125_4
  · exact group125_5
  · exact group125_6
  · exact group125_7
  · exact group125_8
  · exact group125_9
  · exact group125_10
  · exact group125_11
  · exact group125_12
  · exact group125_13
  · exact group125_14
  · exact group125_15
  · exact group125_16
  · exact group125_17
  · exact group125_18
  · exact group125_19
  · exact group125_20
  · exact group125_21

theorem rootsFor125 (q : Binary73.F2E2.Key) (hq : q ∈ keys125) : Pass q := by
  unfold keys125 at hq
  obtain ⟨chunk,mem,member⟩ := List.mem_flatten.mp hq
  simp only [blocks125,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact pass125_0 q member
  · exact pass125_1 q member
  · exact pass125_2 q member
  · exact pass125_3 q member
  · exact pass125_4 q member
  · exact pass125_5 q member
  · exact pass125_6 q member
  · exact pass125_7 q member
  · exact pass125_8 q member
  · exact pass125_9 q member
  · exact pass125_10 q member
  · exact pass125_11 q member
  · exact pass125_12 q member
  · exact pass125_13 q member
  · exact pass125_14 q member
  · exact pass125_15 q member
  · exact pass125_16 q member
  · exact pass125_17 q member
  · exact pass125_18 q member
  · exact pass125_19 q member
  · exact pass125_20 q member
  · exact pass125_21 q member
  · exact pass125_22 q member
  · exact pass125_23 q member
  · exact pass125_24 q member
  · exact pass125_25 q member
  · exact pass125_26 q member
  · exact pass125_27 q member
  · exact pass125_28 q member
  · exact pass125_29 q member
  · exact pass125_30 q member
  · exact pass125_31 q member
  · exact pass125_32 q member
  · exact pass125_33 q member
  · exact pass125_34 q member
  · exact pass125_35 q member
  · exact pass125_36 q member
  · exact pass125_37 q member
  · exact pass125_38 q member
  · exact pass125_39 q member
  · exact pass125_40 q member
  · exact pass125_41 q member
  · exact pass125_42 q member
  · exact pass125_43 q member
  · exact pass125_44 q member
  · exact pass125_45 q member
  · exact pass125_46 q member
  · exact pass125_47 q member
  · exact pass125_48 q member
  · exact pass125_49 q member
  · exact pass125_50 q member

#check clear125
#check rootsFor125
#print axioms clear125
#print axioms rootsFor125

end Binary73.F2E4
