import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf219 : Pf := (.s [(0, 1, 19), (0, 1, 22), (0, 1, 23), (0, 1, 25), (0, 1, 27), (0, 19, 2)] 1 317222135066878695442967691264 (.h [] 220) (.e [(0, 1, 15), (0, 1, 17), (0, 1, 21), (0, 1, 24), (0, 15, 2), (0, 17, 2), (0, 21, 2), (0, 24, 2)] 2))

theorem run219 : run d ents 219 (ents.getD 219 []) pf219 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
