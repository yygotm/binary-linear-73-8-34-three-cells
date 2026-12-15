import Binary73.F3Roots96

namespace Binary73.F3T2
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

def pick_0 : Fin 7 → Option Label := ![some 3,some 3,some 3,some 3,some 3,some 3,some 3]
theorem roots_0 : ∀ s : Fin 7, testRoot q0 s (pick_0 s) = true := by decide +kernel

def pick_1 : Fin 7 → Option Label := ![some 3,some 3,some 3,some 3,some 3,some 3,some 3]
theorem roots_1 : ∀ s : Fin 7, testRoot q1 s (pick_1 s) = true := by decide +kernel

def pick_2 : Fin 7 → Option Label := ![some 4,some 4,some 4,some 4,some 4,some 4,some 4]
theorem roots_2 : ∀ s : Fin 7, testRoot q2 s (pick_2 s) = true := by decide +kernel

def pick_3 : Fin 7 → Option Label := ![some 4,some 4,some 4,some 4,some 4,some 4,some 4]
theorem roots_3 : ∀ s : Fin 7, testRoot q3 s (pick_3 s) = true := by decide +kernel

def pick_4 : Fin 7 → Option Label := ![some 4,some 4,some 4,some 4,some 4,some 4,some 4]
theorem roots_4 : ∀ s : Fin 7, testRoot q4 s (pick_4 s) = true := by decide +kernel

def pick_5 : Fin 7 → Option Label := ![some 4,some 4,some 4,some 4,some 4,some 4,some 4]
theorem roots_5 : ∀ s : Fin 7, testRoot q5 s (pick_5 s) = true := by decide +kernel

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

end Binary73.F3T2
