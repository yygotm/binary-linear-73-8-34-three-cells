import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf451 : Pf := (.s [(0, 0, 21), (0, 0, 24), (0, 0, 25), (0, 0, 28)] 0 33554432 (.h [] 452) (.h [] 455))

theorem run451 : run d ents 451 (ents.getD 451 []) pf451 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
