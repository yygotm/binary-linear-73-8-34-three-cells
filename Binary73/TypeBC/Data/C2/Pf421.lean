import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf421 : Pf := (.s [(0, 2, 16), (0, 2, 17), (0, 2, 19), (0, 2, 20)] 2 9671480343893328235855872 (.h [] 422) (.h [] 424))

theorem run421 : run d ents 421 (ents.getD 421 []) pf421 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
