import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf273 : Pf := (.s [(0, 1, 15), (0, 1, 27)] 1 393216 (.h [] 274) (.h [] 275))

theorem run273 : run d ents 273 (ents.getD 273 []) pf273 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
