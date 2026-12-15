import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf327 : Pf := (.s [(0, 2, 21), (0, 2, 25)] 2 262144 (.h [] 328) (.h [] 330))

theorem run327 : run d ents 327 (ents.getD 327 []) pf327 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
