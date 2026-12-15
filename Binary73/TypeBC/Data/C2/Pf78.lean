import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf78 : Pf := (.s [(0, 1, 19), (0, 1, 22), (0, 1, 23), (0, 1, 25), (0, 1, 27), (0, 23, 2), (0, 27, 2)] 1 281474976776193 (.h [] 79) (.e [(0, 1, 15), (0, 1, 17), (0, 1, 19), (0, 1, 21), (0, 15, 2), (0, 17, 2), (0, 19, 2), (0, 21, 2)] 2))

theorem run78 : run d ents 78 (ents.getD 78 []) pf78 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
