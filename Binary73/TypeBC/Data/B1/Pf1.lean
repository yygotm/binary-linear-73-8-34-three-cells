import Binary73.TypeBC.Data.B1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.B1
open Model Refine Vec RowTab Replay

def pf1 : Pf := (.s [(0, 4, 15)] 4 18095632 (.h [] 2) (.h [] 8))

theorem run1 : run d ents 1 (ents.getD 1 []) pf1 = true := by decide +kernel

end Binary73.TypeBC.Data.B1
