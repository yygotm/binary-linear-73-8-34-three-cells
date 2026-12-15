import Binary73.TypeBC.Data.B2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.B2
open Model Refine Vec RowTab Replay

def pf25 : Pf := (.s [(0, 4, 15), (0, 15, 6)] 4 1118500 (.h [] 26) (.h [] 30))

theorem run25 : run d ents 25 (ents.getD 25 []) pf25 = true := by decide +kernel

end Binary73.TypeBC.Data.B2
