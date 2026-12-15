import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf330 : Pf := (.s [(0, 1, 23), (0, 23, 2)] 1 173623953869026501016101331377050198409687129718767878281659125280985317633 (.h [] 331) (.h [] 334))

theorem run330 : run d ents 330 (ents.getD 330 []) pf330 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
