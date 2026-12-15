import Binary73.TypeBC.Data.B2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.B2
open Model Refine Vec RowTab Replay

def pf45 : Pf := (.s [(0, 1, 22), (0, 1, 24), (0, 1, 26), (0, 1, 28)] 4 5592422 (.h [] 46) (.h [] 71))

theorem run45 : run d ents 45 (ents.getD 45 []) pf45 = true := by decide +kernel

end Binary73.TypeBC.Data.B2
