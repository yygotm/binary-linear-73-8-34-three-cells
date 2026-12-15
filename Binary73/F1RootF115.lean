import Binary73.F1Keys115
import Binary73.F1Test115

namespace Binary73.F1E4
set_option maxHeartbeats 30000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem root20 : Witness key20 10 := by
  unfold Witness
  constructor <;> decide +kernel

theorem root21 : Witness key21 10 := by
  unfold Witness
  constructor <;> decide +kernel

theorem root22 : Witness key22 10 := by
  unfold Witness
  constructor <;> decide +kernel

theorem root23 : Witness key23 10 := by
  unfold Witness
  constructor <;> decide +kernel

#check Binary73.F1E4.root20
#check Binary73.F1E4.root21
#check Binary73.F1E4.root22
#check Binary73.F1E4.root23

#print axioms Binary73.F1E4.root20
#print axioms Binary73.F1E4.root21
#print axioms Binary73.F1E4.root22
#print axioms Binary73.F1E4.root23

end Binary73.F1E4
