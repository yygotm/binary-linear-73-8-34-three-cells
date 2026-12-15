import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf361 : Pf := (.s [(0, 1, 21), (0, 1, 23), (0, 1, 25), (0, 1, 27)] 1 2199023255552 (.h [] 362) (.h [] 369))

theorem run361 : run d ents 361 (ents.getD 361 []) pf361 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
