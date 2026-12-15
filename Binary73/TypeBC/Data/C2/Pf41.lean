import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf41 : Pf := (.s [(0, 1, 21), (0, 1, 23), (0, 1, 25), (0, 1, 27), (0, 23, 2), (0, 27, 2)] 1 36893488147419103232 (.h [] 42) (.h [] 43))

theorem run41 : run d ents 41 (ents.getD 41 []) pf41 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
