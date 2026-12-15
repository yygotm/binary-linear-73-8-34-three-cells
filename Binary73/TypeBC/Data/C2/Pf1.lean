import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf1 : Pf := (.s [(0, 0, 21), (0, 0, 27)] 0 1078066308 (.h [] 2) (.h [] 146))

theorem run1 : run d ents 1 (ents.getD 1 []) pf1 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
