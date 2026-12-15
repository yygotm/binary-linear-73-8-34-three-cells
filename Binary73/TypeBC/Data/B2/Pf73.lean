import Binary73.TypeBC.Data.B2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.B2
open Model Refine Vec RowTab Replay

def pf73 : Pf := (.s [(0, 4, 18), (0, 4, 19), (0, 4, 20)] 4 9 (.h [] 74) (.h [] 78))

theorem run73 : run d ents 73 (ents.getD 73 []) pf73 = true := by decide +kernel

end Binary73.TypeBC.Data.B2
