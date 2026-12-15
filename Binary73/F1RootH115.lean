import Binary73.F1Keys115
import Binary73.F1Test115

namespace Binary73.F1E4
set_option maxHeartbeats 30000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root28 : Witness key28 14 := by
  unfold Witness
  constructor <;> decide +kernel

theorem root29 : Witness key29 14 := by
  unfold Witness
  constructor <;> decide +kernel

theorem root30 : Witness key30 14 := by
  unfold Witness
  constructor <;> decide +kernel

theorem root31 : Witness key31 14 := by
  unfold Witness
  constructor <;> decide +kernel

#check Binary73.F1E4.root28
#check Binary73.F1E4.root29
#check Binary73.F1E4.root30
#check Binary73.F1E4.root31

#print axioms Binary73.F1E4.root28
#print axioms Binary73.F1E4.root29
#print axioms Binary73.F1E4.root30
#print axioms Binary73.F1E4.root31

end Binary73.F1E4
