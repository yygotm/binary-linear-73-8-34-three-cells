import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf243 : Pf := (.s [(0, 1, 21), (0, 1, 23), (0, 1, 25), (0, 1, 27)] 1 36893488147419103232 (.h [] 244) (.h [] 246))

theorem run243 : run d ents 243 (ents.getD 243 []) pf243 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
