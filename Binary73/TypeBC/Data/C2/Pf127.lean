import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf127 : Pf := (.s [(0, 1, 21), (0, 1, 23), (0, 1, 25), (0, 1, 27), (0, 23, 2), (0, 27, 2), (0, 2, 21), (0, 2, 25)] 1 2199023255552 (.h [] 128) (.h [] 130))

theorem run127 : run d ents 127 (ents.getD 127 []) pf127 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
