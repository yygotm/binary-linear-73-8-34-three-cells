import Binary73.TypeBC.Data.B2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.B2
open Model Refine Vec RowTab Replay

def pf152 : Pf := (.s [(0, 4, 15)] 4 1118500 (.h [] 153) (.h [] 157))

theorem run152 : run d ents 152 (ents.getD 152 []) pf152 = true := by decide +kernel

end Binary73.TypeBC.Data.B2
