import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf424 : Pf := (.s [] 0 10633823966279326983230456482242756608 (.h [] 425) (.h [] 427))

theorem run424 : run d ents 424 (ents.getD 424 []) pf424 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
