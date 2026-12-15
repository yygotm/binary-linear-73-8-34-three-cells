import Binary73.F3Roots96

namespace Binary73.F3T2
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

def pick_18 : Fin 7 → Option Label := ![some 13,some 13,some 13,some 13,some 13,some 13,some 13]
theorem roots_18 : ∀ s : Fin 7, testRoot q18 s (pick_18 s) = true := by decide +kernel

def pick_19 : Fin 7 → Option Label := ![some 13,some 13,some 13,some 13,some 13,some 13,some 13]
theorem roots_19 : ∀ s : Fin 7, testRoot q19 s (pick_19 s) = true := by decide +kernel

def pick_20 : Fin 7 → Option Label := ![some 13,some 13,some 13,some 13,some 13,some 13,some 13]
theorem roots_20 : ∀ s : Fin 7, testRoot q20 s (pick_20 s) = true := by decide +kernel

def pick_21 : Fin 7 → Option Label := ![some 13,some 13,some 13,some 13,some 13,some 13,some 13]
theorem roots_21 : ∀ s : Fin 7, testRoot q21 s (pick_21 s) = true := by decide +kernel

def pick_22 : Fin 7 → Option Label := ![some 1,some 1,some 1,some 1,some 1,some 1,some 1]
theorem roots_22 : ∀ s : Fin 7, testRoot q22 s (pick_22 s) = true := by decide +kernel

def pick_23 : Fin 7 → Option Label := ![some 1,some 1,some 1,some 1,some 1,some 1,some 1]
theorem roots_23 : ∀ s : Fin 7, testRoot q23 s (pick_23 s) = true := by decide +kernel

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

end Binary73.F3T2
