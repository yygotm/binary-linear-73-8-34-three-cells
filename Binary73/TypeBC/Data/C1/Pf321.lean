import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf321 : Pf := (.s [] 1 41538374868278621028243970633760768 (.h [] 322) (.h [] 324))

theorem run321 : run d ents 321 (ents.getD 321 []) pf321 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
