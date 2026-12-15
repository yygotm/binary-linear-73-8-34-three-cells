import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf429 : Pf := (.s [(0, 1, 19), (0, 1, 22), (0, 1, 23), (0, 1, 25), (0, 1, 27), (0, 19, 2)] 1 317222135066878695442967691264 (.h [] 430) (.e [(0, 1, 15), (0, 1, 17), (0, 1, 21), (0, 1, 26), (0, 1, 28), (0, 15, 2), (0, 17, 2), (0, 21, 2), (0, 26, 2), (0, 28, 2)] 2))

theorem run429 : run d ents 429 (ents.getD 429 []) pf429 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
