import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf440 : Pf := (.s [(0, 2, 21), (0, 2, 25)] 2 1099511627776 (.h [] 441) (.h [] 443))

theorem run440 : run d ents 440 (ents.getD 440 []) pf440 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
