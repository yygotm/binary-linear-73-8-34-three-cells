import Binary73.TypeBC.Data.B2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.B2
open Model Refine Vec RowTab Replay

def pf36 : Pf := (.s [(0, 4, 15), (0, 15, 6)] 4 2236937 (.h [] 37) (.h [] 41))

theorem run36 : run d ents 36 (ents.getD 36 []) pf36 = true := by decide +kernel

end Binary73.TypeBC.Data.B2
