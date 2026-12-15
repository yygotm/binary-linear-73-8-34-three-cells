import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf465 : Pf := (.s [(0, 1, 19), (0, 1, 27)] 1 5192296858534827628530496329220096 (.h [] 466) (.e [(0, 1, 18), (0, 1, 19), (0, 1, 20), (0, 1, 25), (0, 1, 28), (0, 18, 2), (0, 19, 2), (0, 20, 2), (0, 25, 2), (0, 28, 2)] 2))

theorem run465 : run d ents 465 (ents.getD 465 []) pf465 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
