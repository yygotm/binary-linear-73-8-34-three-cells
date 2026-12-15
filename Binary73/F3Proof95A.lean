import Binary73.F3Roots95

namespace Binary73.F3T3
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

theorem roots_0 : ∀ s : Fin 7, testRoot q0 s = true := by decide +kernel
theorem roots_1 : ∀ s : Fin 7, testRoot q1 s = true := by decide +kernel
theorem roots_2 : ∀ s : Fin 7, testRoot q2 s = true := by decide +kernel
theorem roots_3 : ∀ s : Fin 7, testRoot q3 s = true := by decide +kernel
theorem roots_4 : ∀ s : Fin 7, testRoot q4 s = true := by decide +kernel
theorem roots_5 : ∀ s : Fin 7, testRoot q5 s = true := by decide +kernel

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

end Binary73.F3T3
