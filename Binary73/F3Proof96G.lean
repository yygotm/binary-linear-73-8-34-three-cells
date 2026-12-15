import Binary73.F3Roots96

namespace Binary73.F3T2
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

def pick_36 : Fin 7 → Option Label := ![some 7,some 7,some 7,some 7,some 7,some 7,some 7]
theorem roots_36 : ∀ s : Fin 7, testRoot q36 s (pick_36 s) = true := by decide +kernel

def pick_37 : Fin 7 → Option Label := ![some 7,some 7,some 7,some 7,some 7,some 7,some 7]
theorem roots_37 : ∀ s : Fin 7, testRoot q37 s (pick_37 s) = true := by decide +kernel

def pick_38 : Fin 7 → Option Label := ![some 7,some 7,some 7,some 7,some 7,some 7,some 7]
theorem roots_38 : ∀ s : Fin 7, testRoot q38 s (pick_38 s) = true := by decide +kernel

def pick_39 : Fin 7 → Option Label := ![some 7,some 7,some 7,some 7,some 7,some 7,some 7]
theorem roots_39 : ∀ s : Fin 7, testRoot q39 s (pick_39 s) = true := by decide +kernel

def pick_40 : Fin 7 → Option Label := ![some 7,some 7,some 7,some 7,some 7,some 7,none]
theorem roots_40 : ∀ s : Fin 7, testRoot q40 s (pick_40 s) = true := by decide +kernel

def pick_41 : Fin 7 → Option Label := ![some 7,some 7,some 7,some 7,some 7,some 7,none]
theorem roots_41 : ∀ s : Fin 7, testRoot q41 s (pick_41 s) = true := by decide +kernel

#check roots_36
#check roots_37
#check roots_38
#check roots_39
#check roots_40
#check roots_41
#print axioms roots_36
#print axioms roots_37
#print axioms roots_38
#print axioms roots_39
#print axioms roots_40
#print axioms roots_41

end Binary73.F3T2
