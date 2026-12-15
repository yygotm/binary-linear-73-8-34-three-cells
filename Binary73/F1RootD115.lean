import Binary73.F1Keys115
import Binary73.F1Test115

namespace Binary73.F1E4
set_option maxHeartbeats 30000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root12 : Witness key12 10 := by
  unfold Witness
  constructor <;> decide +kernel

theorem root13 : Witness key13 10 := by
  unfold Witness
  constructor <;> decide +kernel

theorem root14 : Witness key14 10 := by
  unfold Witness
  constructor <;> decide +kernel

theorem root15 : Witness key15 10 := by
  unfold Witness
  constructor <;> decide +kernel

#check Binary73.F1E4.root12
#check Binary73.F1E4.root13
#check Binary73.F1E4.root14
#check Binary73.F1E4.root15

#print axioms Binary73.F1E4.root12
#print axioms Binary73.F1E4.root13
#print axioms Binary73.F1E4.root14
#print axioms Binary73.F1E4.root15

end Binary73.F1E4
