import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf38 : Pf := (.s [(1, 1, 6), (0, 1, 15), (0, 1, 17), (0, 1, 19), (0, 1, 21), (0, 1, 26), (0, 17, 2), (0, 19, 2)] 1 4 (.h [] 39) (.h [] 41))

theorem run38 : run d ents 38 (ents.getD 38 []) pf38 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
