import Binary73.TypeBC.Data.B1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.B1
open Model Refine Vec RowTab Replay

def pf0 : Pf := (.s [(0, 3, 17), (0, 4, 17), (0, 11, 17), (0, 12, 17)] 4 1364491827 (.h [] 1) (.h [] 14))

theorem run0 : run d ents 0 (ents.getD 0 []) pf0 = true := by decide +kernel

end Binary73.TypeBC.Data.B1
