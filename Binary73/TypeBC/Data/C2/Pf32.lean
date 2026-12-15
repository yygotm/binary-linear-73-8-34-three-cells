import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf32 : Pf := (.s [(0, 1, 17), (0, 1, 21), (0, 1, 28)] 1 128 (.e [(0, 1, 15), (0, 1, 19), (0, 15, 2), (0, 19, 2)] 2) (.h [] 33))

theorem run32 : run d ents 32 (ents.getD 32 []) pf32 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
