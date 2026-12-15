import Binary73.F3Roots95

namespace Binary73.F3T3
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

theorem roots_6 : ∀ s : Fin 7, testRoot q6 s = true := by decide +kernel
theorem roots_7 : ∀ s : Fin 7, testRoot q7 s = true := by decide +kernel
theorem roots_8 : ∀ s : Fin 7, testRoot q8 s = true := by decide +kernel
theorem roots_9 : ∀ s : Fin 7, testRoot q9 s = true := by decide +kernel
theorem roots_10 : ∀ s : Fin 7, testRoot q10 s = true := by decide +kernel
theorem roots_11 : ∀ s : Fin 7, testRoot q11 s = true := by decide +kernel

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

end Binary73.F3T3
