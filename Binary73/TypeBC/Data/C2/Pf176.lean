import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf176 : Pf := (.s [(0, 0, 17), (0, 0, 20)] 0 32 (.h [] 177) (.h [] 179))

theorem run176 : run d ents 176 (ents.getD 176 []) pf176 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
