import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf97 : Pf := (.s [(0, 1, 19), (0, 1, 22), (0, 1, 23), (0, 1, 25), (0, 1, 27), (0, 19, 2), (0, 23, 2), (0, 27, 2), (0, 2, 19), (0, 2, 21), (0, 2, 25)] 1 317222135066878695442967691264 (.h [] 98) (.e [(0, 1, 15), (0, 1, 17), (0, 1, 21), (0, 1, 24), (0, 15, 2), (0, 17, 2), (0, 21, 2), (0, 24, 2)] 2))

theorem run97 : run d ents 97 (ents.getD 97 []) pf97 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
