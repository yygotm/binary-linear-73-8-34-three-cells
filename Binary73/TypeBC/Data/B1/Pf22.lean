import Binary73.TypeBC.Data.B1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.B1
open Model Refine Vec RowTab Replay

def pf22 : Pf := (.s [(0, 4, 17), (0, 4, 18), (0, 4, 19), (0, 4, 20), (0, 4, 23), (0, 4, 24), (0, 4, 27), (0, 4, 28)] 4 524352 (.h [] 23) (.h [] 24))

theorem run22 : run d ents 22 (ents.getD 22 []) pf22 = true := by decide +kernel

end Binary73.TypeBC.Data.B1
