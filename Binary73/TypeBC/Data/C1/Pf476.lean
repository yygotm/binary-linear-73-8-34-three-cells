import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf476 : Pf := (.s [(0, 0, 18), (0, 0, 22)] 0 576460889742376960 (.h [] 477) (.h [] 478))

theorem run476 : run d ents 476 (ents.getD 476 []) pf476 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
