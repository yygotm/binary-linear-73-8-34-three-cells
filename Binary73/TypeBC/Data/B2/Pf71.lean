import Binary73.TypeBC.Data.B2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.B2
open Model Refine Vec RowTab Replay

def pf71 : Pf := (.s [(0, 4, 15)] 4 2236937 (.h [] 72) (.h [] 83))

theorem run71 : run d ents 71 (ents.getD 71 []) pf71 = true := by decide +kernel

end Binary73.TypeBC.Data.B2
