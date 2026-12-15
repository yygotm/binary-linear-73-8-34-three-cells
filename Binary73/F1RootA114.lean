import Binary73.F1Check114
import Binary73.F1Test114

namespace Binary73.F1E3
set_option maxHeartbeats 26000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root0 : ∀ s : Fin 7, test key0 1 2 s = true := by decide +kernel

theorem root1 : ∀ s : Fin 7, test key1 1 2 s = true := by decide +kernel

#check Binary73.F1E3.root0
#check Binary73.F1E3.root1

#print axioms Binary73.F1E3.root0
#print axioms Binary73.F1E3.root1

end Binary73.F1E3
