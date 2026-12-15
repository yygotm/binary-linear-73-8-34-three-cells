import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf125 : Pf := (.s [(0, 1, 17), (0, 1, 22), (0, 1, 24), (0, 1, 25), (0, 1, 28), (0, 17, 2)] 1 1128098946875392 (.h [] 126) (.e [(0, 1, 15), (0, 1, 17), (0, 1, 19), (0, 1, 21), (0, 15, 2), (0, 17, 2), (0, 19, 2), (0, 21, 2)] 2))

theorem run125 : run d ents 125 (ents.getD 125 []) pf125 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
