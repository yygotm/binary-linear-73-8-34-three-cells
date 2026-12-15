import Binary73.TypeBC.Data.B2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.B2
open Model Refine Vec RowTab Replay

def pf95 : Pf := (.s [(0, 4, 15)] 4 1118500 (.h [] 96) (.h [] 108))

theorem run95 : run d ents 95 (ents.getD 95 []) pf95 = true := by decide +kernel

end Binary73.TypeBC.Data.B2
