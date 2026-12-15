import Binary73.F2Check105
import Binary73.F2Tables101
import Binary73.F2Keys123_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem group123_0_0 : (Binary73.F2E2.fs1_0.take 1).all (screen keys123 1 2 3) = true := by decide +kernel
theorem group123_0_1 : ((Binary73.F2E2.fs1_0.drop 1).take 1).all (screen keys123 1 2 3) = true := by decide +kernel
theorem group123_0_2 : ((Binary73.F2E2.fs1_0.drop 2).take 1).all (screen keys123 1 2 3) = true := by decide +kernel
theorem group123_0_3 : (Binary73.F2E2.fs1_0.drop 3).all (screen keys123 1 2 3) = true := by decide +kernel
theorem group123_0 : Binary73.F2E2.fs1_0.all (screen keys123 1 2 3) = true :=
  four keys123 1 2 3 Binary73.F2E2.fs1_0 group123_0_0 group123_0_1 group123_0_2 group123_0_3
theorem group123_1_0 : (Binary73.F2E2.fs1_1.take 1).all (screen keys123 1 2 3) = true := by decide +kernel
theorem group123_1_1 : ((Binary73.F2E2.fs1_1.drop 1).take 1).all (screen keys123 1 2 3) = true := by decide +kernel
theorem group123_1_2 : ((Binary73.F2E2.fs1_1.drop 2).take 1).all (screen keys123 1 2 3) = true := by decide +kernel
theorem group123_1_3 : (Binary73.F2E2.fs1_1.drop 3).all (screen keys123 1 2 3) = true := by decide +kernel
theorem group123_1 : Binary73.F2E2.fs1_1.all (screen keys123 1 2 3) = true :=
  four keys123 1 2 3 Binary73.F2E2.fs1_1 group123_1_0 group123_1_1 group123_1_2 group123_1_3
theorem group123_7_0 : (Binary73.F2E2.fs1_7.take 1).all (screen keys123 1 2 3) = true := by decide +kernel
theorem group123_7_1 : ((Binary73.F2E2.fs1_7.drop 1).take 1).all (screen keys123 1 2 3) = true := by decide +kernel
theorem group123_7_2 : ((Binary73.F2E2.fs1_7.drop 2).take 1).all (screen keys123 1 2 3) = true := by decide +kernel
theorem group123_7_3 : (Binary73.F2E2.fs1_7.drop 3).all (screen keys123 1 2 3) = true := by decide +kernel
theorem group123_7 : Binary73.F2E2.fs1_7.all (screen keys123 1 2 3) = true :=
  four keys123 1 2 3 Binary73.F2E2.fs1_7 group123_7_0 group123_7_1 group123_7_2 group123_7_3

#check group123_0_0
#check group123_0_1
#check group123_0_2
#check group123_0_3
#check group123_0
#check group123_1_0
#check group123_1_1
#check group123_1_2
#check group123_1_3
#check group123_1
#check group123_7_0
#check group123_7_1
#check group123_7_2
#check group123_7_3
#check group123_7
#print axioms group123_0_0
#print axioms group123_0_1
#print axioms group123_0_2
#print axioms group123_0_3
#print axioms group123_0
#print axioms group123_1_0
#print axioms group123_1_1
#print axioms group123_1_2
#print axioms group123_1_3
#print axioms group123_1
#print axioms group123_7_0
#print axioms group123_7_1
#print axioms group123_7_2
#print axioms group123_7_3
#print axioms group123_7

end Binary73.F2E4
