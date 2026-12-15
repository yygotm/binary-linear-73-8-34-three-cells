import Binary73.F3Roots98

namespace Binary73.F3T0
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

def pick_20 : Fin 7 → Option Label := ![none,some 4,some 0,some 4,none,some 4,none]
theorem roots_20 : ∀ s : Fin 7, testRoot q20 s (pick_20 s) = true := by decide +kernel

def pick_21 : Fin 7 → Option Label := ![none,some 4,some 0,some 4,none,some 4,none]
theorem roots_21 : ∀ s : Fin 7, testRoot q21 s (pick_21 s) = true := by decide +kernel

def pick_22 : Fin 7 → Option Label := ![none,some 4,some 0,some 4,none,some 4,none]
theorem roots_22 : ∀ s : Fin 7, testRoot q22 s (pick_22 s) = true := by decide +kernel

def pick_23 : Fin 7 → Option Label := ![none,some 4,some 0,some 4,none,some 4,none]
theorem roots_23 : ∀ s : Fin 7, testRoot q23 s (pick_23 s) = true := by decide +kernel

def pick_24 : Fin 7 → Option Label := ![none,some 4,some 0,some 4,none,some 4,none]
theorem roots_24 : ∀ s : Fin 7, testRoot q24 s (pick_24 s) = true := by decide +kernel

def pick_25 : Fin 7 → Option Label := ![none,some 4,some 0,some 4,none,some 4,none]
theorem roots_25 : ∀ s : Fin 7, testRoot q25 s (pick_25 s) = true := by decide +kernel

#check roots_20
#check roots_21
#check roots_22
#check roots_23
#check roots_24
#check roots_25
#print axioms roots_20
#print axioms roots_21
#print axioms roots_22
#print axioms roots_23
#print axioms roots_24
#print axioms roots_25

end Binary73.F3T0
