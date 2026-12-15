import Binary73.F3Roots97

namespace Binary73.F3T1
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

theorem roots_6 : Certificate q6 7 := by decide +kernel
theorem roots_7 : Certificate q7 7 := by decide +kernel
theorem roots_8 : Certificate q8 3 := by decide +kernel
theorem roots_9 : Certificate q9 3 := by decide +kernel
theorem roots_10 : Certificate q10 3 := by decide +kernel
theorem roots_11 : Certificate q11 3 := by decide +kernel

#check roots_6
#check roots_7
#check roots_8
#check roots_9
#check roots_10
#check roots_11
#print axioms roots_6
#print axioms roots_7
#print axioms roots_8
#print axioms roots_9
#print axioms roots_10
#print axioms roots_11

end Binary73.F3T1
