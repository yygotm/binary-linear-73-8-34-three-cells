import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf229 : Pf := (.s [(0, 0, 15), (0, 0, 27)] 0 393216 (.h [] 230) (.h [] 231))

theorem run229 : run d ents 229 (ents.getD 229 []) pf229 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
