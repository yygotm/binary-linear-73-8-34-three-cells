import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf2 : Pf := (.s [(0, 0, 19), (0, 0, 23)] 0 1073780740 (.h [] 3) (.h [] 22))

theorem run2 : run d ents 2 (ents.getD 2 []) pf2 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
