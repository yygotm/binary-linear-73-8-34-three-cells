import Binary73.TypeBC.Data.B2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.B2
open Model Refine Vec RowTab Replay

def pf46 : Pf := (.s [(0, 4, 15)] 4 1118500 (.h [] 47) (.h [] 59))

theorem run46 : run d ents 46 (ents.getD 46 []) pf46 = true := by decide +kernel

end Binary73.TypeBC.Data.B2
