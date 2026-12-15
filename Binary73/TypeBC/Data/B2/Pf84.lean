import Binary73.TypeBC.Data.B2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.B2
open Model Refine Vec RowTab Replay

def pf84 : Pf := (.s [(0, 4, 18), (0, 4, 19), (0, 4, 20)] 4 144 (.h [] 85) (.h [] 89))

theorem run84 : run d ents 84 (ents.getD 84 []) pf84 = true := by decide +kernel

end Binary73.TypeBC.Data.B2
