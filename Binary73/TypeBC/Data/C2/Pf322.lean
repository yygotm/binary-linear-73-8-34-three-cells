import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf322 : Pf := (.s [(0, 1, 21), (0, 1, 23), (0, 1, 25), (0, 1, 27)] 1 36893488147419103232 (.h [] 323) (.h [] 335))

theorem run322 : run d ents 322 (ents.getD 322 []) pf322 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
