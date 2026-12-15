import Binary73.TypeBC.Data.B2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.B2
open Model Refine Vec RowTab Replay

def pf1 : Pf := (.s [(0, 1, 17), (0, 1, 20)] 1 65 (.h [] 2) (.h [] 44))

theorem run1 : run d ents 1 (ents.getD 1 []) pf1 = true := by decide +kernel

end Binary73.TypeBC.Data.B2
