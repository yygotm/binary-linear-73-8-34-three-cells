import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf523 : Pf := (.s [] 0 41538374868278621028243970633760768 (.h [] 524) (.h [] 526))

theorem run523 : run d ents 523 (ents.getD 523 []) pf523 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
