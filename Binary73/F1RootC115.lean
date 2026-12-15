import Binary73.F1Keys115
import Binary73.F1Test115

namespace Binary73.F1E4
set_option maxHeartbeats 30000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root8 : Witness key8 10 := by
  unfold Witness
  constructor <;> decide +kernel

theorem root9 : Witness key9 10 := by
  unfold Witness
  constructor <;> decide +kernel

theorem root10 : Witness key10 10 := by
  unfold Witness
  constructor <;> decide +kernel

theorem root11 : Witness key11 10 := by
  unfold Witness
  constructor <;> decide +kernel

#check Binary73.F1E4.root8
#check Binary73.F1E4.root9
#check Binary73.F1E4.root10
#check Binary73.F1E4.root11

#print axioms Binary73.F1E4.root8
#print axioms Binary73.F1E4.root9
#print axioms Binary73.F1E4.root10
#print axioms Binary73.F1E4.root11

end Binary73.F1E4
