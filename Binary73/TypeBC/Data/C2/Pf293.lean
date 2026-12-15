import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf293 : Pf := (.s [(0, 1, 21), (0, 1, 22), (0, 1, 25), (0, 22, 2)] 1 225434174569820069613754113822661824984874789297977697457194140680 (.h [] 294) (.h [] 300))

theorem run293 : run d ents 293 (ents.getD 293 []) pf293 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
