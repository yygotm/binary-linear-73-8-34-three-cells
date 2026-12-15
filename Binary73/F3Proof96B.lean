import Binary73.F3Roots96

namespace Binary73.F3T2
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

def pick_6 : Fin 7 → Option Label := ![some 0,some 0,some 0,some 0,some 0,some 0,some 0]
theorem roots_6 : ∀ s : Fin 7, testRoot q6 s (pick_6 s) = true := by decide +kernel

def pick_7 : Fin 7 → Option Label := ![some 0,some 0,some 0,some 0,some 0,some 0,some 0]
theorem roots_7 : ∀ s : Fin 7, testRoot q7 s (pick_7 s) = true := by decide +kernel

def pick_8 : Fin 7 → Option Label := ![some 0,some 0,some 0,some 0,some 0,some 0,some 0]
theorem roots_8 : ∀ s : Fin 7, testRoot q8 s (pick_8 s) = true := by decide +kernel

def pick_9 : Fin 7 → Option Label := ![some 0,some 0,some 0,some 0,some 0,some 0,some 0]
theorem roots_9 : ∀ s : Fin 7, testRoot q9 s (pick_9 s) = true := by decide +kernel

def pick_10 : Fin 7 → Option Label := ![some 8,some 8,some 8,some 8,some 8,some 8,some 8]
theorem roots_10 : ∀ s : Fin 7, testRoot q10 s (pick_10 s) = true := by decide +kernel

def pick_11 : Fin 7 → Option Label := ![some 8,some 8,some 8,some 8,some 8,some 8,some 8]
theorem roots_11 : ∀ s : Fin 7, testRoot q11 s (pick_11 s) = true := by decide +kernel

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

end Binary73.F3T2
