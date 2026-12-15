import Binary73.TypeBC.Data.B2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.B2
open Model Refine Vec RowTab Replay

def pf14 : Pf := (.s [(0, 4, 15), (0, 15, 6)] 4 2236937 (.h [] 15) (.h [] 19))

theorem run14 : run d ents 14 (ents.getD 14 []) pf14 = true := by decide +kernel

end Binary73.TypeBC.Data.B2
