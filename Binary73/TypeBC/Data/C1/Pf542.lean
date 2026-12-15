import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf542 : Pf := (.s [] 0 41538374868278621028243970633760768 (.h [] 543) (.h [] 545))

theorem run542 : run d ents 542 (ents.getD 542 []) pf542 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
