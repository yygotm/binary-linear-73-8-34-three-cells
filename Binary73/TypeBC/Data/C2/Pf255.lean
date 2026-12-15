import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf255 : Pf := (.s [(0, 1, 21), (0, 1, 23), (0, 1, 25), (0, 1, 27), (0, 23, 2)] 1 2199023255552 (.h [] 256) (.e [(0, 1, 21), (0, 1, 22), (0, 1, 23), (0, 21, 2), (0, 22, 2), (0, 23, 2)] 2))

theorem run255 : run d ents 255 (ents.getD 255 []) pf255 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
