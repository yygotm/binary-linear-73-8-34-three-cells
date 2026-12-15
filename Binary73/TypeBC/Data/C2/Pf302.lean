import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf302 : Pf := (.s [(0, 1, 20), (0, 1, 28), (0, 28, 2)] 1 1208925819614629174706178 (.h [] 303) (.s [(0, 1, 17), (0, 1, 19), (0, 19, 2), (0, 2, 17)] 1 2658455991569831745807614120560689152 (.e [(0, 1, 15), (0, 1, 17), (0, 1, 19), (0, 15, 2), (0, 17, 2), (0, 19, 2)] 2) (.e [(0, 1, 21), (0, 1, 22), (0, 1, 25), (0, 21, 2), (0, 22, 2), (0, 25, 2), (0, 2, 17), (0, 2, 23), (0, 17, 1), (0, 23, 1)] 1)))

theorem run302 : run d ents 302 (ents.getD 302 []) pf302 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
