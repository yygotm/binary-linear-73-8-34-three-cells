import Binary73.TypeBC.Data.B2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.B2
open Model Refine Vec RowTab Replay

def pf48 : Pf := (.s [(0, 4, 18), (0, 4, 19), (0, 4, 20)] 4 260 (.h [] 49) (.h [] 54))

theorem run48 : run d ents 48 (ents.getD 48 []) pf48 = true := by decide +kernel

end Binary73.TypeBC.Data.B2
