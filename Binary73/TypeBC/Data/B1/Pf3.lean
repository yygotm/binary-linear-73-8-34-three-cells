import Binary73.TypeBC.Data.B1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.B1
open Model Refine Vec RowTab Replay

def pf3 : Pf := (.s [(0, 4, 17), (0, 4, 18), (0, 4, 19), (0, 4, 20), (0, 4, 23), (0, 4, 24), (0, 4, 27), (0, 4, 28)] 4 2064 (.h [] 4) (.h [] 5))

theorem run3 : run d ents 3 (ents.getD 3 []) pf3 = true := by decide +kernel

end Binary73.TypeBC.Data.B1
