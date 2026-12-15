import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf410 : Pf := (.s [(0, 1, 16)] 1 258526511785721131775777621401217866531717807708460650566118681785642908220882551585 (.h [] 411) (.h [] 430))

theorem run410 : run d ents 410 (ents.getD 410 []) pf410 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
