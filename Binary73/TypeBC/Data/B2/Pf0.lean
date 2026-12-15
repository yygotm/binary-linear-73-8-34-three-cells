import Binary73.TypeBC.Data.B2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.B2
open Model Refine Vec RowTab Replay

def pf0 : Pf := (.s [(0, 1, 16), (0, 1, 19), (0, 1, 21), (0, 1, 23), (0, 1, 25), (0, 1, 27), (0, 15, 1), (0, 1, 18)] 1 101 (.h [] 1) (.h [] 142))

theorem run0 : run d ents 0 (ents.getD 0 []) pf0 = true := by decide +kernel

end Binary73.TypeBC.Data.B2
