import Binary73.TypeBC.Data.B2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.B2
open Model Refine Vec RowTab Replay

def pf27 : Pf := (.s [(0, 4, 18), (0, 4, 19), (0, 4, 20), (0, 18, 6), (0, 6, 20)] 4 260 (.h [] 28) (.h [] 29))

theorem run27 : run d ents 27 (ents.getD 27 []) pf27 = true := by decide +kernel

end Binary73.TypeBC.Data.B2
