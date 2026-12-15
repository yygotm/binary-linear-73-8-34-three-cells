import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf156 : Pf := (.s [(0, 0, 17), (0, 0, 20)] 0 2 (.h [] 157) (.h [] 160))

theorem run156 : run d ents 156 (ents.getD 156 []) pf156 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
