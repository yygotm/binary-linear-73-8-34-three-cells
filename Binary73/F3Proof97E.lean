import Binary73.F3Roots97

namespace Binary73.F3T1
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

theorem roots_24 : Certificate q24 2 := by decide +kernel
theorem roots_25 : Certificate q25 2 := by decide +kernel
theorem roots_26 : Certificate q26 2 := by decide +kernel
theorem roots_27 : Certificate q27 2 := by decide +kernel
theorem roots_28 : Certificate q28 6 := by decide +kernel
theorem roots_29 : Certificate q29 6 := by decide +kernel

#check roots_24
#check roots_25
#check roots_26
#check roots_27
#check roots_28
#check roots_29
#print axioms roots_24
#print axioms roots_25
#print axioms roots_26
#print axioms roots_27
#print axioms roots_28
#print axioms roots_29

end Binary73.F3T1
