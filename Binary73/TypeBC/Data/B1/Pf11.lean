import Binary73.TypeBC.Data.B1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.B1
open Model Refine Vec RowTab Replay

def pf11 : Pf := (.s [(0, 4, 17), (0, 4, 23), (0, 4, 24), (0, 4, 27), (0, 4, 28), (0, 17, 0), (0, 17, 8)] 4 8192 (.h [] 12) (.h [] 13))

theorem run11 : run d ents 11 (ents.getD 11 []) pf11 = true := by decide +kernel

end Binary73.TypeBC.Data.B1
