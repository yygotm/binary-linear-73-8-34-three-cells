import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf295 : Pf := (.s [(0, 1, 27), (0, 27, 2)] 1 145796112585602107897526223994286935944354877715343914779820097740850856962 (.h [] 296) (.h [] 306))

theorem run295 : run d ents 295 (ents.getD 295 []) pf295 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
