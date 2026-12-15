import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf193 : Pf := (.s [(0, 1, 21), (0, 1, 23), (0, 1, 25), (0, 1, 27), (0, 21, 2), (0, 25, 2)] 1 36893488147419103232 (.h [] 194) (.h [] 196))

theorem run193 : run d ents 193 (ents.getD 193 []) pf193 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
