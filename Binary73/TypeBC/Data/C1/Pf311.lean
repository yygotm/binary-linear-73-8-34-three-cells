import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf311 : Pf := (.s [] 1 10633823966279326983230456482242756608 (.h [] 312) (.h [] 314))

theorem run311 : run d ents 311 (ents.getD 311 []) pf311 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
