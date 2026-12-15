import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf4 : Pf := (.s [(0, 0, 16), (0, 0, 17), (0, 0, 19), (0, 0, 20), (0, 0, 21), (0, 0, 22), (0, 0, 25), (0, 0, 26)] 0 2048 (.h [] 5) (.h [] 6))

theorem run4 : run d ents 4 (ents.getD 4 []) pf4 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
