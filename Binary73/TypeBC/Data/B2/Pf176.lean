import Binary73.TypeBC.Data.B2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.B2
open Model Refine Vec RowTab Replay

def pf176 : Pf := (.s [(0, 4, 15)] 4 2236937 (.h [] 177) (.h [] 181))

theorem run176 : run d ents 176 (ents.getD 176 []) pf176 = true := by decide +kernel

end Binary73.TypeBC.Data.B2
