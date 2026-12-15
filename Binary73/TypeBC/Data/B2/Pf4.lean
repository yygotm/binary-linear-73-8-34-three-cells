import Binary73.TypeBC.Data.B2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.B2
open Model Refine Vec RowTab Replay

def pf4 : Pf := (.s [(0, 4, 15), (0, 15, 6)] 4 1118500 (.h [] 5) (.h [] 10))

theorem run4 : run d ents 4 (ents.getD 4 []) pf4 = true := by decide +kernel

end Binary73.TypeBC.Data.B2
