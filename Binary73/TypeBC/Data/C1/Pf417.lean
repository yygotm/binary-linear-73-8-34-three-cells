import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf417 : Pf := (.s [] 0 10633823966279326983230456482242756608 (.h [] 418) (.h [] 419))

theorem run417 : run d ents 417 (ents.getD 417 []) pf417 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
