import Binary73.TypeBC.Data.B2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.B2
open Model Refine Vec RowTab Replay

def pf115 : Pf := (.s [(0, 4, 21), (0, 4, 23), (0, 4, 24), (0, 4, 25), (0, 4, 27), (0, 4, 28), (0, 21, 6), (0, 23, 6), (0, 24, 6), (0, 25, 6), (0, 27, 6), (0, 28, 6)] 4 1024 (.h [] 116) (.h [] 118))

theorem run115 : run d ents 115 (ents.getD 115 []) pf115 = true := by decide +kernel

end Binary73.TypeBC.Data.B2
