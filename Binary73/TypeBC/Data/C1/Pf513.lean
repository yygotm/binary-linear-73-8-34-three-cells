import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf513 : Pf := (.s [] 0 41538374868278621028243970633760768 (.h [] 514) (.h [] 515))

theorem run513 : run d ents 513 (ents.getD 513 []) pf513 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
