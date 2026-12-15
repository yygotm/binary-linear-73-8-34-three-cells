import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf46 : Pf := (.s [(0, 1, 27), (0, 27, 2)] 1 145796112585602107897526223994286935944354877715343914779820097740850856962 (.h [] 47) (.h [] 50))

theorem run46 : run d ents 46 (ents.getD 46 []) pf46 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
