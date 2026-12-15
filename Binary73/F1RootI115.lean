import Binary73.F1Keys115
import Binary73.F1Test115

namespace Binary73.F1E4
set_option maxHeartbeats 30000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root32 : Witness key32 14 := by
  unfold Witness
  constructor <;> decide +kernel

theorem root33 : Witness key33 14 := by
  unfold Witness
  constructor <;> decide +kernel

theorem root34 : Witness key34 14 := by
  unfold Witness
  constructor <;> decide +kernel

theorem root35 : Witness key35 14 := by
  unfold Witness
  constructor <;> decide +kernel

#check Binary73.F1E4.root32
#check Binary73.F1E4.root33
#check Binary73.F1E4.root34
#check Binary73.F1E4.root35

#print axioms Binary73.F1E4.root32
#print axioms Binary73.F1E4.root33
#print axioms Binary73.F1E4.root34
#print axioms Binary73.F1E4.root35

end Binary73.F1E4
