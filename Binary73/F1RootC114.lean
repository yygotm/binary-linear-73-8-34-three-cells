import Binary73.F1Check114
import Binary73.F1Test114

namespace Binary73.F1E3
set_option maxHeartbeats 26000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root4 : ∀ s : Fin 7, test key4 1 2 s = true := by decide +kernel

theorem root5 : ∀ s : Fin 7, test key5 1 2 s = true := by decide +kernel

#check Binary73.F1E3.root4
#check Binary73.F1E3.root5

#print axioms Binary73.F1E3.root4
#print axioms Binary73.F1E3.root5

end Binary73.F1E3
