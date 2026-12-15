import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf60 : Pf := (.s [(0, 1, 17), (0, 1, 22), (0, 1, 24), (0, 1, 25), (0, 1, 28)] 1 1128098946875392 (.h [] 61) (.e [(0, 1, 15), (0, 1, 21), (0, 15, 2), (0, 21, 2)] 2))

theorem run60 : run d ents 60 (ents.getD 60 []) pf60 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
