import Binary73.F2Check105
import Binary73.F2Tables101
import Binary73.F2Keys123_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem group123_8_0 : (Binary73.F2E2.fs1_8.take 1).all (screen keys123 1 2 3) = true := by decide +kernel
theorem group123_8_1 : ((Binary73.F2E2.fs1_8.drop 1).take 1).all (screen keys123 1 2 3) = true := by decide +kernel
theorem group123_8_2 : ((Binary73.F2E2.fs1_8.drop 2).take 1).all (screen keys123 1 2 3) = true := by decide +kernel
theorem group123_8_3 : (Binary73.F2E2.fs1_8.drop 3).all (screen keys123 1 2 3) = true := by decide +kernel
theorem group123_8 : Binary73.F2E2.fs1_8.all (screen keys123 1 2 3) = true :=
  four keys123 1 2 3 Binary73.F2E2.fs1_8 group123_8_0 group123_8_1 group123_8_2 group123_8_3
theorem group123_15_0 : (Binary73.F2E2.fs1_15.take 1).all (screen keys123 1 2 3) = true := by decide +kernel
theorem group123_15_1 : ((Binary73.F2E2.fs1_15.drop 1).take 1).all (screen keys123 1 2 3) = true := by decide +kernel
theorem group123_15_2 : ((Binary73.F2E2.fs1_15.drop 2).take 1).all (screen keys123 1 2 3) = true := by decide +kernel
theorem group123_15_3 : (Binary73.F2E2.fs1_15.drop 3).all (screen keys123 1 2 3) = true := by decide +kernel
theorem group123_15 : Binary73.F2E2.fs1_15.all (screen keys123 1 2 3) = true :=
  four keys123 1 2 3 Binary73.F2E2.fs1_15 group123_15_0 group123_15_1 group123_15_2 group123_15_3
theorem group123_16_0 : (Binary73.F2E2.fs1_16.take 1).all (screen keys123 1 2 3) = true := by decide +kernel
theorem group123_16_1 : ((Binary73.F2E2.fs1_16.drop 1).take 1).all (screen keys123 1 2 3) = true := by decide +kernel
theorem group123_16_2 : ((Binary73.F2E2.fs1_16.drop 2).take 1).all (screen keys123 1 2 3) = true := by decide +kernel
theorem group123_16_3 : (Binary73.F2E2.fs1_16.drop 3).all (screen keys123 1 2 3) = true := by decide +kernel
theorem group123_16 : Binary73.F2E2.fs1_16.all (screen keys123 1 2 3) = true :=
  four keys123 1 2 3 Binary73.F2E2.fs1_16 group123_16_0 group123_16_1 group123_16_2 group123_16_3

#check group123_8_0
#check group123_8_1
#check group123_8_2
#check group123_8_3
#check group123_8
#check group123_15_0
#check group123_15_1
#check group123_15_2
#check group123_15_3
#check group123_15
#check group123_16_0
#check group123_16_1
#check group123_16_2
#check group123_16_3
#check group123_16
#print axioms group123_8_0
#print axioms group123_8_1
#print axioms group123_8_2
#print axioms group123_8_3
#print axioms group123_8
#print axioms group123_15_0
#print axioms group123_15_1
#print axioms group123_15_2
#print axioms group123_15_3
#print axioms group123_15
#print axioms group123_16_0
#print axioms group123_16_1
#print axioms group123_16_2
#print axioms group123_16_3
#print axioms group123_16

end Binary73.F2E4
