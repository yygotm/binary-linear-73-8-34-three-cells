import Binary73.F3Roots95

namespace Binary73.F3T3
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

theorem roots_12 : ∀ s : Fin 7, testRoot q12 s = true := by decide +kernel
theorem roots_13 : ∀ s : Fin 7, testRoot q13 s = true := by decide +kernel
theorem roots_14 : ∀ s : Fin 7, testRoot q14 s = true := by decide +kernel
theorem roots_15 : ∀ s : Fin 7, testRoot q15 s = true := by decide +kernel
theorem roots_16 : ∀ s : Fin 7, testRoot q16 s = true := by decide +kernel
theorem roots_17 : ∀ s : Fin 7, testRoot q17 s = true := by decide +kernel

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

end Binary73.F3T3
