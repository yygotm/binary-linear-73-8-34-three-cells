import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf65 : Pf := (.s [(0, 1, 21), (0, 1, 23), (0, 1, 25), (0, 1, 27), (0, 23, 2), (0, 27, 2)] 1 2199023255552 (.h [] 66) (.h [] 67))

theorem run65 : run d ents 65 (ents.getD 65 []) pf65 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
