import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf289 : Pf := (.s [(0, 1, 21)] 1 6338253001141165021883367686208 (.s [(0, 1, 21), (0, 1, 25), (0, 1, 26), (0, 25, 2), (0, 26, 2), (0, 2, 21), (0, 2, 28), (0, 28, 1), (0, 1, 17)] 1 18014398777917440 (.e [(0, 1, 17), (0, 1, 19), (0, 1, 23), (0, 17, 2), (0, 23, 2), (0, 2, 19), (0, 2, 21), (0, 19, 1), (0, 21, 1)] 1) (.e [(0, 1, 16), (0, 1, 19), (0, 1, 28), (0, 16, 2), (0, 19, 2), (0, 28, 2)] 2)) (.h [] 290))

theorem run289 : run d ents 289 (ents.getD 289 []) pf289 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
