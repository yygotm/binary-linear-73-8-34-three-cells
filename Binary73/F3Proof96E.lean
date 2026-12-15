import Binary73.F3Roots96

namespace Binary73.F3T2
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

def pick_24 : Fin 7 → Option Label := ![some 1,some 1,some 1,some 1,some 1,some 1,some 1]
theorem roots_24 : ∀ s : Fin 7, testRoot q24 s (pick_24 s) = true := by decide +kernel

def pick_25 : Fin 7 → Option Label := ![some 1,some 1,some 1,some 1,some 1,some 1,some 1]
theorem roots_25 : ∀ s : Fin 7, testRoot q25 s (pick_25 s) = true := by decide +kernel

def pick_26 : Fin 7 → Option Label := ![some 6,some 6,some 6,some 6,none,some 6,some 6]
theorem roots_26 : ∀ s : Fin 7, testRoot q26 s (pick_26 s) = true := by decide +kernel

def pick_27 : Fin 7 → Option Label := ![some 6,some 6,some 6,some 6,none,some 6,some 6]
theorem roots_27 : ∀ s : Fin 7, testRoot q27 s (pick_27 s) = true := by decide +kernel

def pick_28 : Fin 7 → Option Label := ![some 2,some 2,some 2,some 2,some 2,some 2,some 2]
theorem roots_28 : ∀ s : Fin 7, testRoot q28 s (pick_28 s) = true := by decide +kernel

def pick_29 : Fin 7 → Option Label := ![some 1,some 1,some 1,some 1,some 1,some 1,some 1]
theorem roots_29 : ∀ s : Fin 7, testRoot q29 s (pick_29 s) = true := by decide +kernel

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

end Binary73.F3T2
