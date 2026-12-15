import Binary73.F3Roots97

namespace Binary73.F3T1
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

theorem roots_0 : Certificate q0 3 := by decide +kernel
theorem roots_1 : Certificate q1 0 := by decide +kernel
theorem roots_2 : Certificate q2 3 := by decide +kernel
theorem roots_3 : Certificate q3 0 := by decide +kernel
theorem roots_4 : Certificate q4 7 := by decide +kernel
theorem roots_5 : Certificate q5 7 := by decide +kernel

#check roots_0
#check roots_1
#check roots_2
#check roots_3
#check roots_4
#check roots_5
#print axioms roots_0
#print axioms roots_1
#print axioms roots_2
#print axioms roots_3
#print axioms roots_4
#print axioms roots_5

end Binary73.F3T1
