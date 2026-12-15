import Binary73.TypeBC.Data.B2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.B2
open Model Refine Vec RowTab Replay

def pf2 : Pf := (.s [(0, 1, 15), (0, 1, 16), (0, 1, 18), (0, 1, 19), (0, 1, 22), (0, 1, 24), (0, 1, 26), (0, 1, 28)] 1 1 (.h [] 3) (.h [] 24))

theorem run2 : run d ents 2 (ents.getD 2 []) pf2 = true := by decide +kernel

end Binary73.TypeBC.Data.B2
