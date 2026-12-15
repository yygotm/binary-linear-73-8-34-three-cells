import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf473 : Pf := (.s [(0, 0, 18), (0, 0, 22)] 0 283467841536 (.h [] 474) (.h [] 475))

theorem run473 : run d ents 473 (ents.getD 473 []) pf473 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
