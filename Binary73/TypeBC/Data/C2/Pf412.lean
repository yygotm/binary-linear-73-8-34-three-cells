import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf412 : Pf := (.s [(0, 4, 17), (0, 4, 24)] 4 5192296858534827628530496329220096 (.h [] 413) (.e [(0, 4, 16), (0, 4, 17), (0, 4, 24), (0, 16, 3), (0, 17, 3), (0, 24, 3)] 3))

theorem run412 : run d ents 412 (ents.getD 412 []) pf412 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
