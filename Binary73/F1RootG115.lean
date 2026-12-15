import Binary73.F1Keys115
import Binary73.F1Test115

namespace Binary73.F1E4
set_option maxHeartbeats 30000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root24 : Witness key24 10 := by
  unfold Witness
  constructor <;> decide +kernel

theorem root25 : Witness key25 10 := by
  unfold Witness
  constructor <;> decide +kernel

theorem root26 : Witness key26 10 := by
  unfold Witness
  constructor <;> decide +kernel

theorem root27 : Witness key27 10 := by
  unfold Witness
  constructor <;> decide +kernel

#check Binary73.F1E4.root24
#check Binary73.F1E4.root25
#check Binary73.F1E4.root26
#check Binary73.F1E4.root27

#print axioms Binary73.F1E4.root24
#print axioms Binary73.F1E4.root25
#print axioms Binary73.F1E4.root26
#print axioms Binary73.F1E4.root27

end Binary73.F1E4
