import Binary73.F3Roots95

namespace Binary73.F3T3
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

theorem roots_24 : ∀ s : Fin 7, testRoot q24 s = true := by decide +kernel
theorem roots_25 : ∀ s : Fin 7, testRoot q25 s = true := by decide +kernel
theorem roots_26 : ∀ s : Fin 7, testRoot q26 s = true := by decide +kernel
theorem roots_27 : ∀ s : Fin 7, testRoot q27 s = true := by decide +kernel
theorem roots_28 : ∀ s : Fin 7, testRoot q28 s = true := by decide +kernel
theorem roots_29 : ∀ s : Fin 7, testRoot q29 s = true := by decide +kernel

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

end Binary73.F3T3
