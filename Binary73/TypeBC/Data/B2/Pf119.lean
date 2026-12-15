import Binary73.TypeBC.Data.B2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.B2
open Model Refine Vec RowTab Replay

def pf119 : Pf := (.s [(0, 4, 15)] 4 2236937 (.h [] 120) (.h [] 130))

theorem run119 : run d ents 119 (ents.getD 119 []) pf119 = true := by decide +kernel

end Binary73.TypeBC.Data.B2
