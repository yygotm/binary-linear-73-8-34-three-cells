import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf472 : Pf := (.s [(0, 0, 15), (0, 0, 18), (0, 0, 19), (0, 0, 21), (0, 0, 24), (0, 0, 25), (0, 0, 28)] 0 18014699157192704 (.h [] 473) (.h [] 476))

theorem run472 : run d ents 472 (ents.getD 472 []) pf472 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
