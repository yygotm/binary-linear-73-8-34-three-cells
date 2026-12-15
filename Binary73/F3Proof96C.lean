import Binary73.F3Roots96

namespace Binary73.F3T2
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

def pick_12 : Fin 7 → Option Label := ![some 8,some 8,some 8,some 8,some 8,some 8,some 8]
theorem roots_12 : ∀ s : Fin 7, testRoot q12 s (pick_12 s) = true := by decide +kernel

def pick_13 : Fin 7 → Option Label := ![some 8,some 8,some 8,some 8,some 8,some 8,some 8]
theorem roots_13 : ∀ s : Fin 7, testRoot q13 s (pick_13 s) = true := by decide +kernel

def pick_14 : Fin 7 → Option Label := ![some 0,some 0,some 0,some 0,some 0,some 0,some 0]
theorem roots_14 : ∀ s : Fin 7, testRoot q14 s (pick_14 s) = true := by decide +kernel

def pick_15 : Fin 7 → Option Label := ![some 0,some 0,some 0,some 0,some 0,some 0,some 0]
theorem roots_15 : ∀ s : Fin 7, testRoot q15 s (pick_15 s) = true := by decide +kernel

def pick_16 : Fin 7 → Option Label := ![some 0,some 0,some 0,some 0,some 0,some 0,some 0]
theorem roots_16 : ∀ s : Fin 7, testRoot q16 s (pick_16 s) = true := by decide +kernel

def pick_17 : Fin 7 → Option Label := ![some 0,some 0,some 0,some 0,some 0,some 0,some 0]
theorem roots_17 : ∀ s : Fin 7, testRoot q17 s (pick_17 s) = true := by decide +kernel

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

end Binary73.F3T2
