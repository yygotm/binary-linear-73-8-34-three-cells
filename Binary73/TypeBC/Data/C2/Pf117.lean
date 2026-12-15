import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf117 : Pf := (.s [(0, 1, 21), (0, 1, 23), (0, 1, 25), (0, 1, 27), (0, 23, 2), (0, 27, 2), (0, 2, 21), (0, 2, 25)] 1 36893488147419103232 (.h [] 118) (.h [] 120))

theorem run117 : run d ents 117 (ents.getD 117 []) pf117 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
