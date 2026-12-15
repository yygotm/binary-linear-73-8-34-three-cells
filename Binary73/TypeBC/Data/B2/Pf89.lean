import Binary73.TypeBC.Data.B2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.B2
open Model Refine Vec RowTab Replay

def pf89 : Pf := (.s [(0, 4, 21), (0, 4, 22), (0, 4, 23), (0, 4, 25), (0, 4, 26), (0, 4, 27), (0, 21, 6), (0, 22, 6), (0, 23, 6), (0, 25, 6), (0, 26, 6), (0, 27, 6)] 4 2048 (.h [] 90) (.h [] 92))

theorem run89 : run d ents 89 (ents.getD 89 []) pf89 = true := by decide +kernel

end Binary73.TypeBC.Data.B2
