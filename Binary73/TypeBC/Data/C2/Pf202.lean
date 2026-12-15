import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf202 : Pf := (.s [(0, 1, 21), (0, 1, 23), (0, 1, 25), (0, 1, 27), (0, 21, 2)] 1 2199023255552 (.h [] 203) (.e [(0, 1, 21), (0, 1, 23), (0, 1, 24), (0, 21, 2), (0, 23, 2), (0, 24, 2)] 2))

theorem run202 : run d ents 202 (ents.getD 202 []) pf202 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
