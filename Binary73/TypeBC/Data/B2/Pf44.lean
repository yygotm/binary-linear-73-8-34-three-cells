import Binary73.TypeBC.Data.B2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.B2
open Model Refine Vec RowTab Replay

def pf44 : Pf := (.s [(1, 1, 2), (1, 1, 5), (1, 1, 9), (1, 1, 10), (0, 1, 15), (0, 1, 16), (0, 1, 18), (0, 1, 19), (0, 1, 21), (0, 1, 22), (0, 1, 23), (0, 1, 24), (0, 1, 25), (0, 1, 26), (0, 1, 27), (0, 1, 28), (0, 2, 18), (0, 9, 18), (0, 10, 18)] 1 4 (.h [] 45) (.h [] 94))

theorem run44 : run d ents 44 (ents.getD 44 []) pf44 = true := by decide +kernel

end Binary73.TypeBC.Data.B2
