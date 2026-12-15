import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf81 : Pf := (.s [(0, 0, 21), (0, 0, 23), (0, 0, 27)] 0 288230377225453568 (.h [] 82) (.h [] 83))

theorem run81 : run d ents 81 (ents.getD 81 []) pf81 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
