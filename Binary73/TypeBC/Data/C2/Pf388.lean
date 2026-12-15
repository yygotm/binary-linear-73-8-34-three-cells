import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf388 : Pf := (.s [(0, 1, 21), (0, 1, 24), (0, 1, 25), (0, 1, 28)] 1 65536 (.h [] 389) (.h [] 397))

theorem run388 : run d ents 388 (ents.getD 388 []) pf388 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
