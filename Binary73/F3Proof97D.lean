import Binary73.F3Roots97

namespace Binary73.F3T1
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

theorem roots_18 : Certificate q18 3 := by decide +kernel
theorem roots_19 : Certificate q19 3 := by decide +kernel
theorem roots_20 : Certificate q20 14 := by decide +kernel
theorem roots_21 : Certificate q21 14 := by decide +kernel
theorem roots_22 : Certificate q22 14 := by decide +kernel
theorem roots_23 : Certificate q23 14 := by decide +kernel

#check roots_18
#check roots_19
#check roots_20
#check roots_21
#check roots_22
#check roots_23
#print axioms roots_18
#print axioms roots_19
#print axioms roots_20
#print axioms roots_21
#print axioms roots_22
#print axioms roots_23

end Binary73.F3T1
