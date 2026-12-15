import Binary73.F3Roots97

namespace Binary73.F3T1
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

theorem roots_30 : Certificate q30 6 := by decide +kernel
theorem roots_31 : Certificate q31 6 := by decide +kernel
theorem roots_32 : Certificate q32 7 := by decide +kernel
theorem roots_33 : Certificate q33 7 := by decide +kernel
theorem roots_34 : Certificate q34 7 := by decide +kernel
theorem roots_35 : Certificate q35 7 := by decide +kernel

#check roots_30
#check roots_31
#check roots_32
#check roots_33
#check roots_34
#check roots_35
#print axioms roots_30
#print axioms roots_31
#print axioms roots_32
#print axioms roots_33
#print axioms roots_34
#print axioms roots_35

end Binary73.F3T1
