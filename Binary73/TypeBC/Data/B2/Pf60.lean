import Binary73.TypeBC.Data.B2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.B2
open Model Refine Vec RowTab Replay

def pf60 : Pf := (.s [(0, 4, 18), (0, 4, 19), (0, 4, 20)] 4 66 (.h [] 61) (.h [] 66))

theorem run60 : run d ents 60 (ents.getD 60 []) pf60 = true := by decide +kernel

end Binary73.TypeBC.Data.B2
