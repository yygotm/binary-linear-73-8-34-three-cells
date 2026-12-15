import Binary73.TypeBC.Data.B2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.B2
open Model Refine Vec RowTab Replay

def pf94 : Pf := (.s [(0, 1, 22), (0, 1, 24), (0, 1, 26), (0, 1, 28)] 4 5592422 (.h [] 95) (.h [] 119))

theorem run94 : run d ents 94 (ents.getD 94 []) pf94 = true := by decide +kernel

end Binary73.TypeBC.Data.B2
