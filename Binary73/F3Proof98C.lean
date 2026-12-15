import Binary73.F3Roots98

namespace Binary73.F3T0
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

def pick_10 : Fin 7 → Option Label := ![none,some 4,some 0,some 4,none,some 4,none]
theorem roots_10 : ∀ s : Fin 7, testRoot q10 s (pick_10 s) = true := by decide +kernel

def pick_11 : Fin 7 → Option Label := ![none,some 4,some 0,some 4,none,some 4,none]
theorem roots_11 : ∀ s : Fin 7, testRoot q11 s (pick_11 s) = true := by decide +kernel

def pick_12 : Fin 7 → Option Label := ![none,some 4,some 0,some 4,none,some 4,none]
theorem roots_12 : ∀ s : Fin 7, testRoot q12 s (pick_12 s) = true := by decide +kernel

def pick_13 : Fin 7 → Option Label := ![none,some 4,some 0,some 4,none,some 4,none]
theorem roots_13 : ∀ s : Fin 7, testRoot q13 s (pick_13 s) = true := by decide +kernel

def pick_14 : Fin 7 → Option Label := ![some 0,some 0,some 0,some 0,some 0,some 0,some 0]
theorem roots_14 : ∀ s : Fin 7, testRoot q14 s (pick_14 s) = true := by decide +kernel

#check roots_10
#check roots_11
#check roots_12
#check roots_13
#check roots_14
#print axioms roots_10
#print axioms roots_11
#print axioms roots_12
#print axioms roots_13
#print axioms roots_14

end Binary73.F3T0
