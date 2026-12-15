import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf291 : Pf := (.s [(0, 1, 17), (0, 1, 24)] 1 5192296858534827628530496329220096 (.h [] 292) (.e [(0, 1, 16), (0, 1, 17), (0, 16, 2), (0, 17, 2)] 2))

theorem run291 : run d ents 291 (ents.getD 291 []) pf291 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
