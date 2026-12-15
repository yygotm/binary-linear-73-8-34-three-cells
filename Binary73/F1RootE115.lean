import Binary73.F1Keys115
import Binary73.F1Test115

namespace Binary73.F1E4
set_option maxHeartbeats 30000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root16 : Witness key16 10 := by
  unfold Witness
  constructor <;> decide +kernel

theorem root17 : Witness key17 10 := by
  unfold Witness
  constructor <;> decide +kernel

theorem root18 : Witness key18 6 := by
  unfold Witness
  constructor <;> decide +kernel

theorem root19 : Witness key19 6 := by
  unfold Witness
  constructor <;> decide +kernel

#check Binary73.F1E4.root16
#check Binary73.F1E4.root17
#check Binary73.F1E4.root18
#check Binary73.F1E4.root19

#print axioms Binary73.F1E4.root16
#print axioms Binary73.F1E4.root17
#print axioms Binary73.F1E4.root18
#print axioms Binary73.F1E4.root19

end Binary73.F1E4
