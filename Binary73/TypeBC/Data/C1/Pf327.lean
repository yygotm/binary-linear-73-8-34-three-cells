import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf327 : Pf := (.s [(0, 0, 27)] 0 145796112585602107897526223994286935944354877715343914779820097740850856962 (.h [] 328) (.h [] 407))

theorem run327 : run d ents 327 (ents.getD 327 []) pf327 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
