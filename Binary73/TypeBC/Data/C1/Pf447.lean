import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf447 : Pf := (.s [] 0 10633823966279326983230456482242756608 (.h [] 448) (.h [] 449))

theorem run447 : run d ents 447 (ents.getD 447 []) pf447 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
