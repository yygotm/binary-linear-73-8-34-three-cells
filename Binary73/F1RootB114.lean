import Binary73.F1Check114
import Binary73.F1Test114

namespace Binary73.F1E3
set_option maxHeartbeats 26000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root2 : ∀ s : Fin 7, test key2 1 2 s = true := by decide +kernel

theorem root3 : ∀ s : Fin 7, test key3 1 2 s = true := by decide +kernel

#check Binary73.F1E3.root2
#check Binary73.F1E3.root3

#print axioms Binary73.F1E3.root2
#print axioms Binary73.F1E3.root3

end Binary73.F1E3
