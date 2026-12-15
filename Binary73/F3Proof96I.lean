import Binary73.F3Roots96

namespace Binary73.F3T2
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

def pick_48 : Fin 7 → Option Label := ![some 6,some 6,some 6,some 6,some 6,some 6,some 6]
theorem roots_48 : ∀ s : Fin 7, testRoot q48 s (pick_48 s) = true := by decide +kernel

def pick_49 : Fin 7 → Option Label := ![some 6,some 6,some 6,some 6,some 6,some 6,some 6]
theorem roots_49 : ∀ s : Fin 7, testRoot q49 s (pick_49 s) = true := by decide +kernel

def pick_50 : Fin 7 → Option Label := ![some 2,some 2,some 2,some 2,some 2,some 2,some 2]
theorem roots_50 : ∀ s : Fin 7, testRoot q50 s (pick_50 s) = true := by decide +kernel

def pick_51 : Fin 7 → Option Label := ![some 2,some 2,some 2,some 2,some 2,some 2,some 2]
theorem roots_51 : ∀ s : Fin 7, testRoot q51 s (pick_51 s) = true := by decide +kernel

def pick_52 : Fin 7 → Option Label := ![some 2,some 2,some 2,some 2,some 2,some 2,some 2]
theorem roots_52 : ∀ s : Fin 7, testRoot q52 s (pick_52 s) = true := by decide +kernel

def pick_53 : Fin 7 → Option Label := ![some 2,some 2,some 2,some 2,some 2,some 2,some 2]
theorem roots_53 : ∀ s : Fin 7, testRoot q53 s (pick_53 s) = true := by decide +kernel

#check roots_48
#check roots_49
#check roots_50
#check roots_51
#check roots_52
#check roots_53
#print axioms roots_48
#print axioms roots_49
#print axioms roots_50
#print axioms roots_51
#print axioms roots_52
#print axioms roots_53

end Binary73.F3T2
