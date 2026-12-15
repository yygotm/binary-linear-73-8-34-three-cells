import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf87 : Pf := (.s [(0, 0, 15)] 0 55213970774324510299665119107794559193138943435950785891188224370409472 (.h [] 88) (.h [] 91))

theorem run87 : run d ents 87 (ents.getD 87 []) pf87 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
