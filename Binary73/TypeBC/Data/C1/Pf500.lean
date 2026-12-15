import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf500 : Pf := (.s [] 0 41538374868278621028243970633760768 (.h [] 501) (.h [] 502))

theorem run500 : run d ents 500 (ents.getD 500 []) pf500 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
