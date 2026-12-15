import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F3Cut96
import Binary73.F4Frame89

namespace Binary73.F1E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

/-- A single offset i for all seven shapes, including K. -/
abbrev Witness (q : Binary73.F2E2.Key) (i : Fin 16) : Prop :=
  Binary73.F4T1.weightAt 2 q.2.1.2.2 i = 56 ∧
    ∀ s : Fin 7, Binary73.F3T2.fails (Binary73.F2E2.boxFor q) (2,i) 56 s = true

#check Binary73.F1E4.Witness

#print axioms Binary73.F1E4.Witness

end Binary73.F1E4
