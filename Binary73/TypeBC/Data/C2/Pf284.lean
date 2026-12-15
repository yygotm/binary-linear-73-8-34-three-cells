import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf284 : Pf := (.s [(0, 1, 22), (0, 1, 25), (0, 1, 26), (0, 25, 2)] 1 3256553218445769449624883128067845702340246807802937360 (.h [] 285) (.h [] 288))

theorem run284 : run d ents 284 (ents.getD 284 []) pf284 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
