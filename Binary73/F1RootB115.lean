import Binary73.F1Keys115
import Binary73.F1Test115

namespace Binary73.F1E4
set_option maxHeartbeats 30000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root4 : Witness key4 14 := by
  unfold Witness
  constructor <;> decide +kernel

theorem root5 : Witness key5 14 := by
  unfold Witness
  constructor <;> decide +kernel

theorem root6 : Witness key6 14 := by
  unfold Witness
  constructor <;> decide +kernel

theorem root7 : Witness key7 14 := by
  unfold Witness
  constructor <;> decide +kernel

#check Binary73.F1E4.root4
#check Binary73.F1E4.root5
#check Binary73.F1E4.root6
#check Binary73.F1E4.root7

#print axioms Binary73.F1E4.root4
#print axioms Binary73.F1E4.root5
#print axioms Binary73.F1E4.root6
#print axioms Binary73.F1E4.root7

end Binary73.F1E4
