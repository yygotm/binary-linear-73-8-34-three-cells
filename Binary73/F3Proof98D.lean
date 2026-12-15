import Binary73.F3Roots98

namespace Binary73.F3T0
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

def pick_15 : Fin 7 → Option Label := ![some 0,some 0,some 0,some 0,some 0,some 0,some 0]
theorem roots_15 : ∀ s : Fin 7, testRoot q15 s (pick_15 s) = true := by decide +kernel

def pick_16 : Fin 7 → Option Label := ![none,some 4,none,some 4,none,some 4,none]
theorem roots_16 : ∀ s : Fin 7, testRoot q16 s (pick_16 s) = true := by decide +kernel

def pick_17 : Fin 7 → Option Label := ![none,some 4,none,some 4,none,some 4,none]
theorem roots_17 : ∀ s : Fin 7, testRoot q17 s (pick_17 s) = true := by decide +kernel

def pick_18 : Fin 7 → Option Label := ![none,some 4,some 0,some 4,none,some 4,none]
theorem roots_18 : ∀ s : Fin 7, testRoot q18 s (pick_18 s) = true := by decide +kernel

def pick_19 : Fin 7 → Option Label := ![none,some 4,some 0,some 4,none,some 4,none]
theorem roots_19 : ∀ s : Fin 7, testRoot q19 s (pick_19 s) = true := by decide +kernel

#check roots_15
#check roots_16
#check roots_17
#check roots_18
#check roots_19
#print axioms roots_15
#print axioms roots_16
#print axioms roots_17
#print axioms roots_18
#print axioms roots_19

end Binary73.F3T0
