import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf490 : Pf := (.s [(0, 1, 19), (0, 1, 22), (0, 1, 23), (0, 1, 25), (0, 1, 27), (0, 22, 2)] 1 281474976776193 (.h [] 491) (.e [(0, 1, 15), (0, 1, 17), (0, 1, 21), (0, 15, 2), (0, 17, 2), (0, 21, 2)] 2))

theorem run490 : run d ents 490 (ents.getD 490 []) pf490 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
