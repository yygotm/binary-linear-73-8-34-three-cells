import Binary73.F1Keys115
import Binary73.F1Test115

namespace Binary73.F1E4
set_option maxHeartbeats 30000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root0 : Witness key0 14 := by
  unfold Witness
  constructor <;> decide +kernel

theorem root1 : Witness key1 14 := by
  unfold Witness
  constructor <;> decide +kernel

theorem root2 : Witness key2 14 := by
  unfold Witness
  constructor <;> decide +kernel

theorem root3 : Witness key3 14 := by
  unfold Witness
  constructor <;> decide +kernel

#check Binary73.F1E4.root0
#check Binary73.F1E4.root1
#check Binary73.F1E4.root2
#check Binary73.F1E4.root3

#print axioms Binary73.F1E4.root0
#print axioms Binary73.F1E4.root1
#print axioms Binary73.F1E4.root2
#print axioms Binary73.F1E4.root3

end Binary73.F1E4
