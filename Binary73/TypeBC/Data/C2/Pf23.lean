import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf23 : Pf := (.s [(1, 0, 1), (0, 0, 15), (0, 0, 21), (0, 0, 22), (0, 0, 25)] 0 1024 (.h [] 24) (.h [] 104))

theorem run23 : run d ents 23 (ents.getD 23 []) pf23 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
