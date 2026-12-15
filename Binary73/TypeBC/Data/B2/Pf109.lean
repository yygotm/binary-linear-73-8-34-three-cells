import Binary73.TypeBC.Data.B2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.B2
open Model Refine Vec RowTab Replay

def pf109 : Pf := (.s [(0, 4, 18), (0, 4, 19), (0, 4, 20)] 4 66 (.h [] 110) (.h [] 115))

theorem run109 : run d ents 109 (ents.getD 109 []) pf109 = true := by decide +kernel

end Binary73.TypeBC.Data.B2
