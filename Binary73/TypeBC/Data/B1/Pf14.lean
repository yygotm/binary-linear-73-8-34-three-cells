import Binary73.TypeBC.Data.B1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.B1
open Model Refine Vec RowTab Replay

def pf14 : Pf := (.s [(0, 4, 15)] 4 2793406604 (.h [] 15) (.h [] 21))

theorem run14 : run d ents 14 (ents.getD 14 []) pf14 = true := by decide +kernel

end Binary73.TypeBC.Data.B1
