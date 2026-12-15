import Binary73.F3Roots95

namespace Binary73.F3T3
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

theorem roots_18 : ∀ s : Fin 7, testRoot q18 s = true := by decide +kernel
theorem roots_19 : ∀ s : Fin 7, testRoot q19 s = true := by decide +kernel
theorem roots_20 : ∀ s : Fin 7, testRoot q20 s = true := by decide +kernel
theorem roots_21 : ∀ s : Fin 7, testRoot q21 s = true := by decide +kernel
theorem roots_22 : ∀ s : Fin 7, testRoot q22 s = true := by decide +kernel
theorem roots_23 : ∀ s : Fin 7, testRoot q23 s = true := by decide +kernel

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

end Binary73.F3T3
