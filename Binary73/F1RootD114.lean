import Binary73.F1Check114
import Binary73.F1Test114

namespace Binary73.F1E3
set_option maxHeartbeats 26000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root6 : ∀ s : Fin 7, test key6 3 0 s = true := by decide +kernel

theorem root7 : ∀ s : Fin 7, test key7 3 0 s = true := by decide +kernel

#check Binary73.F1E3.root6
#check Binary73.F1E3.root7

#print axioms Binary73.F1E3.root6
#print axioms Binary73.F1E3.root7

end Binary73.F1E3
