import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf492 : Pf := (.s [] 0 41538374868278621028243970633760768 (.h [] 493) (.h [] 494))

theorem run492 : run d ents 492 (ents.getD 492 []) pf492 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
