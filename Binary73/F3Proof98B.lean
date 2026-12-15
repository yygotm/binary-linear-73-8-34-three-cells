import Binary73.F3Roots98

namespace Binary73.F3T0
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

def pick_5 : Fin 7 → Option Label := ![none,some 4,none,some 4,none,some 4,none]
theorem roots_5 : ∀ s : Fin 7, testRoot q5 s (pick_5 s) = true := by decide +kernel

def pick_6 : Fin 7 → Option Label := ![none,some 4,some 0,some 4,none,some 4,none]
theorem roots_6 : ∀ s : Fin 7, testRoot q6 s (pick_6 s) = true := by decide +kernel

def pick_7 : Fin 7 → Option Label := ![none,some 4,some 0,some 4,none,some 4,none]
theorem roots_7 : ∀ s : Fin 7, testRoot q7 s (pick_7 s) = true := by decide +kernel

def pick_8 : Fin 7 → Option Label := ![none,some 4,some 0,some 4,none,some 4,none]
theorem roots_8 : ∀ s : Fin 7, testRoot q8 s (pick_8 s) = true := by decide +kernel

def pick_9 : Fin 7 → Option Label := ![none,some 4,some 0,some 4,none,some 4,none]
theorem roots_9 : ∀ s : Fin 7, testRoot q9 s (pick_9 s) = true := by decide +kernel

#check roots_5
#check roots_6
#check roots_7
#check roots_8
#check roots_9
#print axioms roots_5
#print axioms roots_6
#print axioms roots_7
#print axioms roots_8
#print axioms roots_9

end Binary73.F3T0
