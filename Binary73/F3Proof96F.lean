import Binary73.F3Roots96

namespace Binary73.F3T2
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

def pick_30 : Fin 7 → Option Label := ![some 2,some 2,some 2,some 2,some 2,some 2,some 2]
theorem roots_30 : ∀ s : Fin 7, testRoot q30 s (pick_30 s) = true := by decide +kernel

def pick_31 : Fin 7 → Option Label := ![some 1,some 1,some 1,some 1,some 1,some 1,some 1]
theorem roots_31 : ∀ s : Fin 7, testRoot q31 s (pick_31 s) = true := by decide +kernel

def pick_32 : Fin 7 → Option Label := ![some 3,some 3,some 3,some 3,some 3,some 3,some 3]
theorem roots_32 : ∀ s : Fin 7, testRoot q32 s (pick_32 s) = true := by decide +kernel

def pick_33 : Fin 7 → Option Label := ![some 3,some 3,some 3,some 3,some 3,some 3,some 3]
theorem roots_33 : ∀ s : Fin 7, testRoot q33 s (pick_33 s) = true := by decide +kernel

def pick_34 : Fin 7 → Option Label := ![some 3,some 3,some 3,some 3,some 3,some 3,some 3]
theorem roots_34 : ∀ s : Fin 7, testRoot q34 s (pick_34 s) = true := by decide +kernel

def pick_35 : Fin 7 → Option Label := ![some 3,some 3,some 3,some 3,some 3,some 3,some 3]
theorem roots_35 : ∀ s : Fin 7, testRoot q35 s (pick_35 s) = true := by decide +kernel

#check roots_30
#check roots_31
#check roots_32
#check roots_33
#check roots_34
#check roots_35
#print axioms roots_30
#print axioms roots_31
#print axioms roots_32
#print axioms roots_33
#print axioms roots_34
#print axioms roots_35

end Binary73.F3T2
