import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf279 : Pf := (.s [(0, 1, 21), (0, 1, 24), (0, 1, 25), (0, 1, 28)] 1 309485009821345068724781056 (.h [] 280) (.e [(0, 1, 21), (0, 1, 22), (0, 1, 23), (0, 1, 24), (0, 21, 2), (0, 22, 2), (0, 23, 2), (0, 24, 2)] 2))

theorem run279 : run d ents 279 (ents.getD 279 []) pf279 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
