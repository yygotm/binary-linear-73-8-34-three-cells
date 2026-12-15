import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf399 : Pf := (.s [(0, 2, 16), (0, 2, 17), (0, 2, 19), (0, 2, 20), (0, 2, 21), (0, 2, 25)] 2 4835703278458516698824704 (.h [] 400) (.h [] 403))

theorem run399 : run d ents 399 (ents.getD 399 []) pf399 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
