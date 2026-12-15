import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf0 : Pf := (.s [] 0 388557469437010785520426967371781092818121484884979123544238454824034117888303379257 (.h [] 1) (.h [] 327))

theorem run0 : run d ents 0 (ents.getD 0 []) pf0 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
