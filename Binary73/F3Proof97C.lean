import Binary73.F3Roots97

namespace Binary73.F3T1
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

theorem roots_12 : Certificate q12 11 := by decide +kernel
theorem roots_13 : Certificate q13 11 := by decide +kernel
theorem roots_14 : Certificate q14 11 := by decide +kernel
theorem roots_15 : Certificate q15 11 := by decide +kernel
theorem roots_16 : Certificate q16 3 := by decide +kernel
theorem roots_17 : Certificate q17 3 := by decide +kernel

#check roots_12
#check roots_13
#check roots_14
#check roots_15
#check roots_16
#check roots_17
#print axioms roots_12
#print axioms roots_13
#print axioms roots_14
#print axioms roots_15
#print axioms roots_16
#print axioms roots_17

end Binary73.F3T1
