import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf141 : Pf := (.s [(0, 1, 19), (0, 1, 22), (0, 1, 23), (0, 1, 25), (0, 1, 27), (0, 23, 2), (0, 27, 2), (0, 2, 19)] 1 317222135066878695442967691264 (.h [] 142) (.e [(0, 1, 15), (0, 1, 17), (0, 15, 2), (0, 17, 2)] 2))

theorem run141 : run d ents 141 (ents.getD 141 []) pf141 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
