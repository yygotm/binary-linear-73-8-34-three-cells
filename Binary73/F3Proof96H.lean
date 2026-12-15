import Binary73.F3Roots96

namespace Binary73.F3T2
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

def pick_42 : Fin 7 → Option Label := ![some 3,some 3,some 3,some 3,some 3,some 3,some 3]
theorem roots_42 : ∀ s : Fin 7, testRoot q42 s (pick_42 s) = true := by decide +kernel

def pick_43 : Fin 7 → Option Label := ![some 1,some 1,some 1,some 1,some 1,some 1,some 1]
theorem roots_43 : ∀ s : Fin 7, testRoot q43 s (pick_43 s) = true := by decide +kernel

def pick_44 : Fin 7 → Option Label := ![some 3,some 3,some 3,some 3,some 3,some 3,some 3]
theorem roots_44 : ∀ s : Fin 7, testRoot q44 s (pick_44 s) = true := by decide +kernel

def pick_45 : Fin 7 → Option Label := ![some 1,some 1,some 1,some 1,some 1,some 1,some 1]
theorem roots_45 : ∀ s : Fin 7, testRoot q45 s (pick_45 s) = true := by decide +kernel

def pick_46 : Fin 7 → Option Label := ![some 6,some 6,some 6,some 6,some 6,some 6,some 6]
theorem roots_46 : ∀ s : Fin 7, testRoot q46 s (pick_46 s) = true := by decide +kernel

def pick_47 : Fin 7 → Option Label := ![some 6,some 6,some 6,some 6,some 6,some 6,some 6]
theorem roots_47 : ∀ s : Fin 7, testRoot q47 s (pick_47 s) = true := by decide +kernel

#check roots_42
#check roots_43
#check roots_44
#check roots_45
#check roots_46
#check roots_47
#print axioms roots_42
#print axioms roots_43
#print axioms roots_44
#print axioms roots_45
#print axioms roots_46
#print axioms roots_47

end Binary73.F3T2
